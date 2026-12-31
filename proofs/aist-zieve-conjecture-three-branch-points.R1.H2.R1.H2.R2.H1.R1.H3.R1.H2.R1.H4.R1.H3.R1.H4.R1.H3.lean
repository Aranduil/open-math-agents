import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1

-- Proof of aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3
-- Source: adapted from proofs/aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H2.lean (@pokemonlover1234)

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3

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

/-- Genus-0 `HasR1Edge` when `w < v` via `universal_multiTree`, `multiTree_to_edge_1v`,
    and `w - 1` iterations of `hasR1Edge_lift_opA_iter`. -/
private lemma hasR1Edge_h0_of_lt {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hwv : w < v) (hbr_ne : br ≠ 0)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (br + ((v - w) ::ₘ cr)).gcd * (br.card + cr.card) ≤ d - w) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hcr_pos : ∀ y ∈ (v - w) ::ₘ cr, 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hwv; omega
    · exact hcrp y hy'
  have hgcd_pos : 0 < (br + ((v - w) ::ₘ cr)).gcd :=
    multiset_gcd_pos (by simp) (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcr_pos x h)
  have hle_mt : br.card + cr.card ≤ d - w := by
    have : 1 * (br.card + cr.card) ≤ (br + ((v - w) ::ₘ cr)).gcd * (br.card + cr.card) :=
      Nat.mul_le_mul_right _ hgcd_pos
    clear * - this hgcd; omega
  have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) :=
    universal_multiTree (br.card + ((v - w) ::ₘ cr).card) rfl hbr_ne (by simp) hbrp hcr_pos
      (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hwv; omega)
      (by rw [Multiset.card_cons]; clear * - hgcd; simpa [Nat.add_sub_cancel] using hgcd)
  have hedge1 : HasMultiTreeEdgeAt (d - w + 1) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
    multiTree_to_edge_1v (by clear * - hwv; omega) (by clear * - hcs hwv; omega)
      (by clear * - hle_mt; omega) (by simpa [Nat.add_sub_cancel] using hmt)
  have hr1 : HasR1Edge (d - w + 1) (br.card + cr.card + 1) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1Edge_of_multiTreeEdgeAt hedge1)
  have hr2 := hasR1Edge_lift_opA_iter (w - 1) (by clear * - hle_mt; omega) hr1
  have hr3 := hasR1Edge_cast (d' := d) (by clear * - hbs hw1; omega) rfl hr2
  rwa [show 1 + (w - 1) = w by clear * - hw1; omega,
    show v - w + 1 + (w - 1) = v by clear * - hw1 hwv; omega] at hr3

/-- Symmetric genus-0 `HasR1Edge` when `v < w`. -/
private lemma hasR1Edge_h0_of_gt {d w v : ℕ} {br cr : Multiset ℕ}
    (hv1 : 1 ≤ v) (hvw : v < w) (hcr_ne : cr ≠ 0)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (((w - v) ::ₘ br) + cr).gcd * (br.card + cr.card) ≤ d - v) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have h1 := hasR1Edge_h0_of_lt hv1 hvw hcr_ne hcrp hbrp hcs hbs
    (by rw [add_comm cr ((w - v) ::ₘ br), add_comm cr.card br.card]; exact hgcd)
  exact hasR1Edge_cast rfl (by rw [add_comm cr.card br.card]) (hasR1Edge_symm h1)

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

/-- `minSum (M.sort (· ≤ ·)) k` is at most the sum of any `k`-element submultiset of `M`. -/
private lemma minSum_le_submultiset_sum {M A : Multiset ℕ} {k : ℕ}
    (hA_le : A ≤ M) (hA_card : A.card = k) (hk_pos : 1 ≤ k) :
    minSum (M.sort (· ≤ ·)) k ≤ A.sum := by
  rcases Multiset.le_iff_exists_add.mp hA_le with ⟨B, hM_eq⟩
  set SL := M.sort (· ≤ ·)
  have hSL_len : SL.length = M.card := Multiset.length_sort _
  have hSL_sort : SL.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hk_le : k ≤ SL.length := by
    rw [hSL_len, hM_eq, Multiset.card_add, hA_card]; omega
  have hkm1 : k - 1 < SL.length := by omega
  set t := SL[k - 1]'hkm1
  have htake_le : ∀ x ∈ SL.take k, x ≤ t := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    exact list_getElem_mono_of_pairwise hSL_sort (by simp at hi; omega) hkm1
  have hdrop_ge : ∀ x ∈ SL.drop k, t ≤ x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    exact list_getElem_mono_of_pairwise hSL_sort (by omega) (by simp at hj; omega)
  have htk_len : (SL.take k).length = k := by simp [hk_le]
  have htk_eq : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum + (SL.take k).sum = k * t := by
    have haux : ∀ l : List ℕ, (∀ x ∈ l, x ≤ t) →
        (l.map (fun x => t - x)).sum + l.sum = l.length * t := by
      intro l hl; induction l with
      | nil => simp
      | cons a r ih =>
        have ha := hl a (by simp)
        have ihr := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    have h1 := haux (SL.take k) htake_le
    rw [htk_len] at h1
    simpa [Multiset.map_coe, Multiset.sum_coe] using h1
  have hdr_zero : ((SL.drop k : Multiset ℕ).map (fun x => t - x)).sum = 0 := by
    rw [Multiset.map_coe, Multiset.sum_coe]
    have haux : ∀ l : List ℕ, (∀ x ∈ l, t ≤ x) → (l.map (fun x => t - x)).sum = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons a r ih =>
        have ha := hl a (by simp)
        simp only [List.map_cons, List.sum_cons, Nat.sub_eq_zero_of_le ha, zero_add]
        exact ih (fun x hx => hl x (by simp [hx]))
    exact haux (SL.drop k) hdrop_ge
  have hall_map : ((SL.take k : Multiset ℕ).map (fun x => t - x)).sum =
      (A.map (fun x => t - x)).sum + (B.map (fun x => t - x)).sum := by
    have h1 : (SL : Multiset ℕ) = (SL.take k : Multiset ℕ) + (SL.drop k : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop]
    have h2 := congrArg (fun m => (m.map (fun x => t - x)).sum) h1
    rw [M.sort_eq (· ≤ ·), hM_eq, Multiset.map_add, Multiset.sum_add,
      Multiset.map_add, Multiset.sum_add, hdr_zero, add_zero] at h2
    exact h2.symm
  have hA_ge : A.card * t ≤ (A.map (fun x => t - x)).sum + A.sum := by
    clear hA_le hA_card hM_eq htk_eq hdr_zero hall_map
    induction A using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]; omega
  rw [hA_card] at hA_ge
  simp only [minSum]; omega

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

private lemma orbSet_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
  ext x
  simp only [mem_orbSet, Finset.mem_union]
  exact sameCycle_mul_swap p hab x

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

/-- `H3` `h₂ = 0` magic theorem: when all elements of `br + cr` are `≥ 2`, `w ≠ v`, and
    `gcd(br + cr) * (br.card + cr.card) ≤ max br.sum cr.sum` (automatic when `gcd = 1`!),
    `HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v` holds unconditionally. -/
private lemma hasR1Edge_h0_of_h3_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv : w ≠ v)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr2 : ∀ y ∈ cr, 2 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hgcd : (br + cr).gcd * (br.card + cr.card) ≤ max br.sum cr.sum) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  by_cases hlt : w < v
  · have hbr_ne : br ≠ 0 := by
      intro h0; subst h0; simp at hbs; omega
    apply hasR1Edge_h0_of_lt hw1 hlt hbr_ne
      (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega) hbs hcs
    have hdiff : v - w + cr.sum = br.sum := by omega
    have hg_eq : (br + ((v - w) ::ₘ cr)).gcd = (br + cr).gcd := by
      apply Nat.dvd_antisymm
      · refine Multiset.dvd_gcd.mpr fun x hx => Multiset.gcd_dvd ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · refine Multiset.dvd_gcd.mpr fun x hx => ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with h | rfl | h
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h))
        · have hd_br : (br + cr).gcd ∣ br.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hy))
          have hd_cr : (br + cr).gcd ∣ cr.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
          exact (Nat.dvd_add_left hd_cr).mp (hdiff.symm ▸ hd_br)
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h))
    rw [hg_eq]
    have hmax : max br.sum cr.sum = br.sum := max_eq_left (by omega)
    rw [hmax] at hgcd; omega
  · have hgt : v < w := by omega
    have hcr_ne : cr ≠ 0 := by
      intro h0; subst h0; simp at hcs; omega
    apply hasR1Edge_h0_of_gt hv1 hgt hcr_ne
      (fun x hx => by have := hbr2 x hx; omega) (fun y hy => by have := hcr2 y hy; omega) hbs hcs
    have hdiff : w - v + br.sum = cr.sum := by omega
    have hg_eq : (((w - v) ::ₘ br) + cr).gcd = (br + cr).gcd := by
      apply Nat.dvd_antisymm
      · refine Multiset.dvd_gcd.mpr fun x hx => Multiset.gcd_dvd ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · refine Multiset.dvd_gcd.mpr fun x hx => ?_
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h) | h
        · have hd_br : (br + cr).gcd ∣ br.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hy))
          have hd_cr : (br + cr).gcd ∣ cr.sum :=
            Multiset.dvd_sum fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
          exact (Nat.dvd_add_left hd_br).mp (hdiff.symm ▸ hd_cr)
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h))
        · exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h))
    rw [hg_eq]
    have hmax : max br.sum cr.sum = cr.sum := max_eq_right (by omega)
    rw [hmax] at hgcd; omega

/-- Iterate `lift_opA` `t` times at a tracked `(w, v)` dart `u`, raising `d, w, v` by `+t`
    and adding `t` fixed points to `x`. -/
private lemma lift_opA_iter (t : ℕ) :
    ∀ {d w v : ℕ} {a b c : Multiset ℕ} {x y z : Perm (Fin d)} (u : Fin d),
    x * y * z = 1 → Transitive x y z →
    fullCycleType x = a → fullCycleType y = w ::ₘ b → fullCycleType z = v ::ₘ c →
    oL y u = w → oL z u = v →
    ∃ x' y' z' : Perm (Fin (d + t)),
      fullCycleType x' = a + Multiset.replicate t 1 ∧
      fullCycleType y' = (w + t) ::ₘ b ∧
      fullCycleType z' = (v + t) ::ₘ c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  induction t with
  | zero =>
    intro d w v a b c x y z _ hxyz htr hfx hfy hfz _ _
    exact ⟨x, y, z, by simpa using hfx, hfy, hfz, hxyz, htr⟩
  | succ t ih =>
    intro d w v a b c x y z u hxyz htr hfx hfy hfz hyu hzu
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sm, _, hz_sm⟩
    have hfx1' : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) = a + {1} := by rw [hfx1, hfx]
    have hfy1' : fullCycleType (swap u.succ 0 * ext0 y) = (w + 1) ::ₘ b := by
      rw [hyu, hfy] at hfy1
      exact add_right_cancel (b := {w}) (by rw [hfy1]; simp only [← Multiset.singleton_add]; abel)
    have hfz1' : fullCycleType (ext0 z * swap u.succ 0) = (v + 1) ::ₘ c := by
      rw [hzu, hfz] at hfz1
      exact add_right_cancel (b := {v}) (by rw [hfz1]; simp only [← Multiset.singleton_add]; abel)
    rcases ih u.succ hxyz1 htr1 hfx1' hfy1' hfz1'
      ((hy_sm u (Perm.SameCycle.refl y u)).1.trans (by rw [hyu]))
      ((hz_sm u (Perm.SameCycle.refl z u)).1.trans (by rw [hzu])) with
      ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
    have hd : d + 1 + t = d + (t + 1) := by omega
    exact realizable_cast hd ⟨x', y', z',
      by rw [hfx', add_assoc, Multiset.replicate_add, Multiset.replicate_one]; abel,
      by rw [hfy', show w + 1 + t = w + (t + 1) by omega],
      by rw [hfz', show v + 1 + t = v + (t + 1) by omega], hxyz', htr'⟩

/-- `r2_lift_opWB_opA`: `r2_lift_opWB` followed by `t` iterations of `lift_opA` at the handle dart `p_a`,
    raising `(wa + 2, vb + 2) → (wa + 2 + t, vb + 2 + t)` and adding `t` fixed points to `x`. -/
private lemma r2_lift_opWB_opA (t : ℕ) {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa vb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ b₂') (v₂ ::ₘ vb ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2 + t)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀) + t) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + 2 + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (vb + 2 + t) ::ₘ (c₁' + c₂') ∧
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
  rcases exists_other_elem_of_fullCycleType z₂ u₂ (by rw [hzu₂, hfz₂]) with ⟨vb_d, hnz_vb, hvb⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ vb_d with ⟨eb, heb_z, heb_x⟩
  have hoeb_z : oL z₂ eb = vb := (oL_of_sameCycle heb_z).symm.trans hvb
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hnz_ebu : ¬ z₂.SameCycle eb u₂ := fun h => hnz_vb (heb_z.trans h).symm
  rcases lift_opB hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hz2'_sc0, hz2'_other, _, hy2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂
  set z₂' := swap eb.succ (0 : Fin (d₂ + 1)) * ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = 1 ::ₘ w₂ ::ₘ b₂' := by rw [hfy₂', hfy₂, multiset_add_singleton]
  have hfz₂'_eq : fullCycleType z₂' = v₂ ::ₘ (vb + 1) ::ₘ c₂' := by
    rw [hoeb_z, hfz₂] at hfz₂'
    exact add_right_cancel (by rw [hfz₂']; simp only [← Multiset.singleton_add]; abel)
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_succ u₂).1.trans hyu₂
  have hny2'_u20 : ¬ y₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero y₂ u₂
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_other u₂ hnz_ebu).1.trans hzu₂
  have hnz2'_0u2 : ¬ z₂'.SameCycle 0 u₂.succ := fun h => (hz2'_other u₂ hnz_ebu).2 (hz2'_sc0.trans h)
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
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h => hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h => hny2'_u20 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h)
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h => hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h => hnz2'_0u2 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h).symm
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]; exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]; exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = vb + 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0, hoeb_z]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (wa + 2) ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, 1} : Multiset ℕ) = {wa + 1} + {1} := rfl
    rw [hpair, show wa + 1 + 1 = wa + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (vb + 2) ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, vb + 1} : Multiset ℕ) = {1} + {vb + 1} := rfl
    rw [hpair, show 1 + (vb + 1) = vb + 2 by omega] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  have hoy4_a : oL (y₃ * swap p_a p_b) p_a = wa + 2 := by
    rw [oL_mul_swap_left y₃ hny₃, hoy3_a, hoy3_b]
  have hoz4_a : oL (swap p_a p_b * z₃) p_a = vb + 2 := by
    rw [oL_swap_mul_left z₃ hnz₃, hoz3_a, hoz3_b]; omega
  rcases lift_opA_iter t p_a hxyz₄ htr₄ hfx₃ hfy₄_eq hfz₄_eq hoy4_a hoz4_a with
    ⟨xf, yf, zf, hfx_f, hfy_f, hfz_f, hxyz_f, htr_f⟩
  refine realizable_cast (by omega) ⟨xf, yf, zf, ?_, ?_, ?_, hxyz_f, htr_f⟩
  · rw [hfx_f, Multiset.replicate_add ((d₁ - p₀) + (d₂ - q₀)) t]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy_f, Multiset.cons_swap]
  · rw [hfz_f, Multiset.cons_swap]

/-- `r2_lift_opWW_opA`: `r2_lift_opWW` followed by `t` iterations of `lift_opA` at the handle dart `p_a`,
    raising `(wa + wb + 2, 2) → (wa + wb + 2 + t, 2 + t)` and adding `t` fixed points to `x`. -/
private lemma r2_lift_opWW_opA (t : ℕ) {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa wb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ wb ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2 + t)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀) + t) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + wb + 2 + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (2 + t) ::ₘ (c₁' + c₂') ∧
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
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h => hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h => hny2'_0u2 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h).symm
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h => hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h => permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h => hnz2'_u20 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h)
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]; exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]; exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = wb + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0, hoeb_y]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (wa + wb + 2) ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, wb + 1} : Multiset ℕ) = {wa + 1} + {wb + 1} := rfl
    rw [hpair, show wa + 1 + (wb + 1) = wa + wb + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = 2 ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  have hoy4_a : oL (y₃ * swap p_a p_b) p_a = wa + wb + 2 := by
    rw [oL_mul_swap_left y₃ hny₃, hoy3_a, hoy3_b]; omega
  have hoz4_a : oL (swap p_a p_b * z₃) p_a = 2 := by
    rw [oL_swap_mul_left z₃ hnz₃, hoz3_a, hoz3_b]
  rcases lift_opA_iter t p_a hxyz₄ htr₄ hfx₃ hfy₄_eq hfz₄_eq hoy4_a hoz4_a with
    ⟨xf, yf, zf, hfx_f, hfy_f, hfz_f, hxyz_f, htr_f⟩
  refine realizable_cast (by omega) ⟨xf, yf, zf, ?_, ?_, ?_, hxyz_f, htr_f⟩
  · rw [hfx_f, Multiset.replicate_add ((d₁ - p₀) + (d₂ - q₀)) t]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy_f, Multiset.cons_swap]
  · rw [hfz_f, Multiset.cons_swap]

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

/-- `glue_2edge_r1_opA`: glues two `HasR1Edge` constellations and applies `lift_opA_iter t`
    at the merged `(w₁ + w₂, v₁ + v₂)` vertex (`s ↦ s₁ + s₂ + t`, `w ↦ w₁ + w₂ + t`, `v ↦ v₁ + v₂ + t`). -/
private lemma glue_2edge_r1_opA (t : ℕ) {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + t)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q) + t) 1 ∧
      fullCycleType y = (w₁ + w₂ + t) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂ + t) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  set i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  set i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  set x0 := permSum x₁ x₂
  set y0 := permSum y₁ y₂ * swap i₁ i₂
  set z0 := swap i₁ i₂ * permSum z₁ z₂
  have hxyz0 : x0 * y0 * z0 = 1 := by
    calc x0 * y0 * z0 = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by
          dsimp only [x0, y0, z0]; group
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by simp [← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr0 : Transitive x0 y0 z0 := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx0 : fullCycleType x0 = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 := by
    rw [show x0 = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; ac_rfl
  have hns_y := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hns_z := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy0 : fullCycleType y0 = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hns_y
    rw [permSum_fullCycleType, hfy₁, hfy₂, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂] at hm
    exact add_right_cancel (b := {w₁, w₂}) (by
      dsimp only [y0]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢; rw [hm]; ac_rfl)
  have hfz0 : fullCycleType z0 = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁ z₂) hns_z
    rw [permSum_fullCycleType, hfz₁, hfz₂, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂] at hm
    exact add_right_cancel (b := {v₁, v₂}) (by
      dsimp only [z0]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢; rw [hm]; ac_rfl)
  have hy0_u : oL y0 i₁ = w₁ + w₂ := by
    have horb := orbSet_mul_swap_left (permSum y₁ y₂) hns_y
    rw [oL, horb, Finset.card_union_of_disjoint]
    · exact congrArg₂ (· + ·) ((permSum_oL_inl y₁ y₂ u₁).trans hyu₁) ((permSum_oL_inr y₁ y₂ u₂).trans hyu₂)
    · rw [Finset.disjoint_left]; intro e he1 he2
      exact hns_y ((mem_orbSet.mp he1).trans (mem_orbSet.mp he2).symm)
  have hz0_u : oL z0 i₁ = v₁ + v₂ := by
    have hz0_inv : z0⁻¹ = permSum z₁⁻¹ z₂⁻¹ * swap i₁ i₂ := by
      simp [z0, mul_inv_rev, permSum_inv]
    rw [← oL_inv, hz0_inv]
    have hns_zi : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ := permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ u₁ u₂
    have horb := orbSet_mul_swap_left (permSum z₁⁻¹ z₂⁻¹) hns_zi
    rw [oL, horb, Finset.card_union_of_disjoint]
    · have h1 : oL (permSum z₁⁻¹ z₂⁻¹) i₁ = v₁ := by rw [permSum_oL_inl, oL_inv, hzu₁]
      have h2 : oL (permSum z₁⁻¹ z₂⁻¹) i₂ = v₂ := by rw [permSum_oL_inr, oL_inv, hzu₂]
      exact congrArg₂ (· + ·) h1 h2
    · rw [Finset.disjoint_left]; intro e he1 he2
      exact hns_zi ((mem_orbSet.mp he1).trans (mem_orbSet.mp he2).symm)
  rcases lift_opA_iter t i₁ hxyz0 htr0 hfx0 hfy0 hfz0 hy0_u hz0_u with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  refine ⟨x', y', z', ?_, hfy', hfz', hxyz', htr'⟩
  rw [hfx', Multiset.replicate_add ((d₁ - p) + (d₂ - q)) t 1]
  simp only [← Multiset.singleton_add]; ac_rfl

-- =========================================================================
-- Section 0: Core Helpers, Universal GCD Lemmas, Star & 1-Cycle Free Kills
-- =========================================================================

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

private lemma h2_hasR1Edge_h0_star_c {d w v : ℕ} {cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hcr2 : ∀ y ∈ cr, 2 ≤ y) (hcr_ne : cr ≠ 0)
    (hwd : w = d) (hcs : v + cr.sum = d) :
    HasR1Edge d (cr.card + 1) (w ::ₘ 0) (v ::ₘ cr) w v := by
  have hcr_sum_ge : 2 * cr.card ≤ cr.sum := h2_ms_ge_sum hcr2
  have hcr_card_pos : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
  have hwv : w ≠ v := by omega
  have hgcd : ((0 : Multiset ℕ) + cr).gcd * ((0 : Multiset ℕ).card + cr.card) ≤
      max (0 : Multiset ℕ).sum cr.sum := by
    simp only [zero_add, Multiset.card_zero, Multiset.sum_zero, Nat.zero_le, max_eq_right]
    have hle : ∀ y ∈ cr, cr.gcd ≤ y := fun y hy =>
      Nat.le_of_dvd (by have := hcr2 y hy; omega) (Multiset.gcd_dvd hy)
    exact h2_ms_ge_sum hle
  simpa using hasR1Edge_h0_of_h3_ne hw1 hv1 hwv (by simp) hcr2 (by simpa using hwd) hcs hgcd

/-- Universal `2 * g ≤ M` genus-0 marked-edge lemma: whenever every element of `br` and `cr`
    is `≥ M ≥ 2` and `2 * (br + cr).gcd ≤ M`, `HasR1Edge` holds for any `w ≠ v`. -/
private lemma h2_hasR1Edge_h0_of_2g_le_M {d w v M : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv : w ≠ v) (hM2 : 2 ≤ M)
    (hbrM : ∀ x ∈ br, M ≤ x) (hcrM : ∀ y ∈ cr, M ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (h2g : 2 * (br + cr).gcd ≤ M) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hbM : M * br.card ≤ br.sum := h2_ms_ge_sum hbrM
  have hcM : M * cr.card ≤ cr.sum := h2_ms_ge_sum hcrM
  have hmul : 2 * ((br + cr).gcd * (br.card + cr.card)) ≤ M * (br.card + cr.card) := by
    calc 2 * ((br + cr).gcd * (br.card + cr.card))
        = (2 * (br + cr).gcd) * (br.card + cr.card) := by ring
      _ ≤ M * (br.card + cr.card) := Nat.mul_le_mul_right _ h2g
  have hsum : M * (br.card + cr.card) ≤ br.sum + cr.sum := by
    rw [Nat.mul_add]; omega
  exact hasR1Edge_h0_of_h3_ne hw1 hv1 hwv
    (fun x hx => le_trans hM2 (hbrM x hx)) (fun y hy => le_trans hM2 (hcrM y hy))
    hbs hcs (by omega)

/-- Corollary: if `M ∈ br + cr` and some `y ∈ br + cr` satisfies `¬ (M ∣ y)`, then `2 * gcd ≤ M`. -/
private lemma h2_two_mul_gcd_le_of_nondiv {M y : ℕ} {S : Multiset ℕ}
    (hM2 : 2 ≤ M) (hM_in : M ∈ S) (hy_in : y ∈ S) (hndvd : ¬ M ∣ y) :
    2 * S.gcd ≤ M := by
  have hg_dvd_M : S.gcd ∣ M := Multiset.gcd_dvd hM_in
  have hg_dvd_y : S.gcd ∣ y := Multiset.gcd_dvd hy_in
  rcases hg_dvd_M with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
  have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hq; exact hndvd (hq ▸ hg_dvd_y)
  have hq2 : 2 ≤ q := by omega
  have : S.gcd * 2 ≤ S.gcd * q := Nat.mul_le_mul_left _ hq2
  omega

private lemma h2_direct_glue {d f1 f2 s w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (_hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hd2_lo : f2 ≤ d2) (hd2_hi : d2 ≤ f2 + s)
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + b1.sum = d - d2) (hc1s : v1 + c1.sum = d - d2)
    (hcard1 : (w1 ::ₘ b1).card + (v1 ::ₘ c1).card + 2 = f1 + 1)
    (ht2 : HasR1Edge d2 f2 (w2 ::ₘ b2) (v2 ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht1 : HasR1Edge (d - d2) f1 (w1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 :=
    hasR1Edge_universal (h := 1) (by omega) (by omega) (by omega)
      hw1 hv1 hwv1 hb1p hc1p hb1s hc1s hcard1
  have hgl := glue_2edge_r1_opA 0 ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · simp only [add_zero]; rw [show d - d2 - f1 + (d2 - f2) = s by omega]
  · simp only [add_zero, hww]
  · simp only [add_zero, hvv]

private lemma h2_opWB_glue {d f1 f2 s x0 y0 w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hx0 : 3 ≤ x0) (hxy : x0 ≤ y0) (ht_s : x0 - 3 ≤ s)
    (hd2_lo : f2 - 1 ≤ d2) (hd2_hi : d2 ≤ f2 - 1 + (s - (x0 - 3)))
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + 1 + b1.sum = d + 1 - x0 - d2)
    (hc1s : v1 + c1.sum = d + 1 - x0 - d2)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ b2) (v2 ::ₘ (y0 - x0 + 1) ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ x0 ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set t := x0 - 3
  set ex := y0 - x0 + 1
  set d1 := d + 1 - x0 - d2
  have ht1 : HasR1Edge d1 (f1 - 1) (w1 ::ₘ 1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 := by
    have h1 := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1) (cr := c1)
      (by simp only [Multiset.card_cons]; omega)
      hw1 hv1 hwv1
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hb1p x hx')
      hc1p
      (by simp only [Multiset.sum_cons]; omega)
      hc1s
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b1))
    rwa [show (1 ::ₘ b1).card + c1.card + 1 = f1 - 1 by simp only [Multiset.card_cons]; omega] at h1
  have hgl := r2_lift_opWB_opA t (by omega : 1 ≤ f1 - 1) (by omega) (by omega : 1 ≤ f2 - 1) (by omega) ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · rw [show f1 - 1 + 1 = f1 by omega, show f2 - 1 + 1 = f2 by omega,
      show d1 - (f1 - 1) + (d2 - (f2 - 1)) + t = s by omega]
  · rw [hww, show 1 + 2 + t = x0 by omega]
  · rw [hvv, show ex + 2 + t = y0 by omega]

private lemma h2_opWW_glue {d f1 f2 s x0 y0 w v w1 w2 v1 v2 d2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (_hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hx0 : 2 ≤ x0) (hxy : x0 + 2 ≤ y0) (ht_s : x0 - 2 ≤ s)
    (hd2_lo : f2 - 1 ≤ d2) (hd2_hi : d2 ≤ f2 - 1 + (s - (x0 - 2)))
    (hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (_hv2 : 1 ≤ v2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hwv1 : 3 ≤ w1 + v1)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hc1p : ∀ y ∈ c1, 1 ≤ y)
    (hb1s : w1 + 1 + b1.sum = d - x0 - d2)
    (hc1s : v1 + c1.sum = d - x0 - d2)
    (hcard1 : b1.card + c1.card = f1 - 3)
    (ht2 : HasR1Edge d2 (f2 - 1) (w2 ::ₘ (y0 - x0 - 1) ::ₘ b2) (v2 ::ₘ c2) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ y0 ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ x0 ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set t := x0 - 2
  set ex := y0 - x0 - 1
  set d1 := d - x0 - d2
  have ht1 : HasR1Edge d1 (f1 - 1) (w1 ::ₘ 1 ::ₘ b1) (v1 ::ₘ c1) w1 v1 := by
    have h1 := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1)
      (br := 1 ::ₘ b1) (cr := c1)
      (by simp only [Multiset.card_cons]; omega)
      hw1 hv1 hwv1
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hb1p x hx')
      hc1p
      (by simp only [Multiset.sum_cons]; omega)
      hc1s
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b1))
    rwa [show (1 ::ₘ b1).card + c1.card + 1 = f1 - 1 by simp only [Multiset.card_cons]; omega] at h1
  have hgl := r2_lift_opWW_opA t (by omega : 1 ≤ f1 - 1) (by omega) (by omega : 1 ≤ f2 - 1) (by omega) ht1 ht2
  refine h2_real_cast (by omega) ?_ ?_ ?_ hgl
  · rw [show f1 - 1 + 1 = f1 by omega, show f2 - 1 + 1 = f2 by omega,
      show d1 - (f1 - 1) + (d2 - (f2 - 1)) + t = s by omega]
  · rw [hww, show 1 + ex + 2 + t = y0 by omega]
  · rw [hvv, show 2 + t = x0 by omega]

/-- Generalized downward perturbation breaking `w2 = v2` WITHOUT needing `w ≤ v`! -/
private lemma h2_step_down_avoid_eq_any {Lb : List ℕ} {w v kb sb sc d2 d2_lo d2_hi : ℕ}
    {b2 c2 : Multiset ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hgb : maxGapOk (w - 2) Lb)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkb : kb ≤ Lb.length)
    (hd_lo : d2_lo ≤ d2) (hd_hi : d2 ≤ d2_hi)
    (hmn : minSum Lb kb < b2.sum) (hmx : b2.sum ≤ maxSum Lb kb)
    (hw2_eq : d2 - sb - b2.sum = d2 - sc - c2.sum)
    (hw2_b : 1 ≤ d2 - sb - b2.sum ∧ d2 - sb - b2.sum ≤ w - 1)
    (hv2_b : 1 ≤ d2 - sc - c2.sum ∧ d2 - sc - c2.sum ≤ v - 1)
    (hroom : d2_lo + (d2 - sb - b2.sum) - 1 ≤ d2) :
    ∃ (d2' : ℕ) (b1' b2' : Multiset ℕ) (w1' w2' v1' v2' : ℕ),
      d2_lo ≤ d2' ∧ d2' ≤ d2_hi ∧
      (Lb : Multiset ℕ) = b1' + b2' ∧ b2'.card = kb ∧
      w2' + sb + b2'.sum = d2' ∧ v2' + sc + c2.sum = d2' ∧
      w1' + w2' = w ∧ v1' + v2' = v ∧
      1 ≤ w1' ∧ 1 ≤ w2' ∧ 1 ≤ v1' ∧ 1 ≤ v2' ∧
      3 ≤ w1' + v1' ∧ 3 ≤ w2' + v2' ∧ w2' ≠ v2' := by
  have hcond : b2.sum - (w - 2) ≤ minSum Lb kb ∨ maxSum Lb kb ≤ b2.sum - 1 ∨
      w - 2 ≤ (b2.sum - 1) - (b2.sum - (w - 2)) + 1 := by
    by_cases h1 : b2.sum ≤ w - 2
    · left; omega
    · right; right; omega
  rcases discrete_ivt_sorted hsb hgb hkb (by omega : b2.sum - (w - 2) ≤ b2.sum - 1)
      (by omega : minSum Lb kb ≤ b2.sum - 1) (by omega : b2.sum - (w - 2) ≤ maxSum Lb kb) hcond with
    ⟨b2', b1', hsp, hcard, hlo', hhi'⟩
  set Δ := b2.sum - b2'.sum
  set w2 := d2 - sb - b2.sum
  have hΔ : 1 ≤ Δ ∧ Δ ≤ w - 2 ∧ b2'.sum + Δ = b2.sum := by clear * - hlo' hhi' hw3 hmn; omega
  have hw2_sum : w2 + sb + b2.sum = d2 ∧ w2 + sc + c2.sum = d2 := by clear * - hw2_eq hw2_b; omega
  by_cases hδ : w2 + Δ ≤ w - 1
  · by_cases h11 : w2 + Δ = w - 1 ∧ w2 = v - 1
    · refine ⟨d2 - 1, b1', b2', 2, w - 2, 2, v - 2,
        by clear * - hroom h11 hv3; omega, by clear * - hd_hi; omega,
        by rw [hsp, add_comm], hcard,
        by clear * - hΔ hw2_sum h11 hw3; omega, by clear * - hw2_sum h11 hv3; omega,
        by clear * - hw3; omega, by clear * - hv3; omega,
        by omega, by clear * - hw3; omega, by omega, by clear * - hv3; omega,
        by omega, by clear * - h11 hΔ hw3 hv3; omega, by clear * - h11 hΔ hw3 hv3; omega⟩
    · refine ⟨d2, b1', b2', w - (w2 + Δ), w2 + Δ, v - w2, w2, hd_lo, hd_hi, by rw [hsp, add_comm],
        hcard, by clear * - hΔ hw2_sum; omega, by clear * - hw2_sum; omega,
        by clear * - hδ hw3; omega, by clear * - hv2_b hw2_eq; omega,
        by clear * - hδ hw3; omega, by clear * - hw2_b; omega,
        by clear * - hv2_b hw2_eq; omega, by clear * - hw2_b; omega,
        by clear * - hδ hw2_b hv2_b hw2_eq hΔ h11 hw3 hv3; omega, by clear * - hw2_b hΔ; omega,
        by clear * - hΔ; omega⟩
  · set δ := w2 + Δ - (w - 1)
    have hδ_lt : 1 ≤ δ ∧ δ ≤ w2 - 1 := by clear * - hδ hΔ hw2_b hw3; omega
    refine ⟨d2 - δ, b1', b2', 1, w - 1, v - (w2 - δ), w2 - δ,
      by clear * - hroom hδ_lt; omega, by clear * - hd_hi; omega,
      by rw [hsp, add_comm], hcard,
      by clear * - hΔ hw2_sum hδ hw3; omega, by clear * - hw2_sum hδ_lt; omega,
      by clear * - hw3; omega, by clear * - hv2_b hw2_eq hδ_lt; omega,
      le_rfl, by clear * - hw3; omega, by clear * - hv2_b hw2_eq hδ_lt; omega,
      by clear * - hδ_lt; omega, by clear * - hv2_b hw2_eq hδ_lt; omega,
      by clear * - hw3 hδ_lt; omega, by clear * - hw2_b hδ_lt hw3; omega⟩

/-- Generalized upward perturbation breaking `w2 = v2` with explicit gap `G ≤ min w v - 2`. -/
private lemma h2_step_up_avoid_eq_G {Lb : List ℕ} {G w v kb sb sc d2 d2_lo d2_hi : ℕ}
    {b2 c2 : Multiset ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hgb : maxGapOk G Lb)
    (hG1 : 1 ≤ G) (_hGw : G ≤ w - 2) (hGv : G ≤ v - 2)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkb : kb ≤ Lb.length)
    (hd_lo : d2_lo ≤ d2) (hd_hi : d2 ≤ d2_hi)
    (hmn : minSum Lb kb ≤ b2.sum) (hmx : b2.sum < maxSum Lb kb)
    (hw2_eq : d2 - sb - b2.sum = d2 - sc - c2.sum)
    (hw2_b : 1 ≤ d2 - sb - b2.sum ∧ d2 - sb - b2.sum ≤ w - 1)
    (hv2_b : 1 ≤ d2 - sc - c2.sum ∧ d2 - sc - c2.sum ≤ v - 1)
    (hroom : d2 + G + 1 ≤ d2_hi + (d2 - sb - b2.sum) ∨ G + 1 ≤ d2 - sb - b2.sum) :
    ∃ (d2' : ℕ) (b1' b2' : Multiset ℕ) (w1' w2' v1' v2' : ℕ),
      d2_lo ≤ d2' ∧ d2' ≤ d2_hi ∧
      (Lb : Multiset ℕ) = b1' + b2' ∧ b2'.card = kb ∧
      w2' + sb + b2'.sum = d2' ∧ v2' + sc + c2.sum = d2' ∧
      w1' + w2' = w ∧ v1' + v2' = v ∧
      1 ≤ w1' ∧ 1 ≤ w2' ∧ 1 ≤ v1' ∧ 1 ≤ v2' ∧
      3 ≤ w1' + v1' ∧ 3 ≤ w2' + v2' ∧ w2' ≠ v2' := by
  have hlt_max : b2.sum + 1 ≤ maxSum Lb kb := by omega
  rcases discrete_ivt_sorted hsb hgb hkb (by omega : b2.sum + 1 ≤ b2.sum + G)
      (by omega : minSum Lb kb ≤ b2.sum + G) hlt_max (Or.inr (Or.inr (by omega))) with
    ⟨b2', b1', hsp, hcard, hlo', hhi'⟩
  set Δ := b2'.sum - b2.sum
  set w2 := d2 - sb - b2.sum
  have hΔ : 1 ≤ Δ ∧ Δ ≤ G ∧ b2'.sum = b2.sum + Δ := by clear * - hlo' hhi' hG1; omega
  have hw2_sum : w2 + sb + b2.sum = d2 ∧ w2 + sc + c2.sum = d2 := by clear * - hw2_eq hw2_b; omega
  by_cases hδ : Δ + 1 ≤ w2
  · refine ⟨d2, b1', b2', w - (w2 - Δ), w2 - Δ, v - w2, w2, hd_lo, hd_hi, by rw [hsp, add_comm],
      hcard, by clear * - hΔ hw2_sum hδ; omega, by clear * - hw2_sum; omega,
      by clear * - hw2_b hδ hΔ hw3; omega, by clear * - hv2_b hw2_eq; omega,
      by clear * - hw2_b hδ hΔ hw3; omega, by clear * - hδ; omega,
      by clear * - hv2_b hw2_eq; omega, by clear * - hw2_b; omega,
      by clear * - hw2_b hv2_b hw2_eq hδ hΔ hw3 hv3; omega, by clear * - hw2_b hδ hΔ; omega,
      by clear * - hδ hΔ; omega⟩
  · set δ := Δ + 1 - w2
    refine ⟨d2 + δ, b1', b2', w - 1, 1, v - (w2 + δ), w2 + δ, by clear * - hd_lo; omega,
      by clear * - hd_hi hroom hΔ hw2_b hδ hGv; omega, by rw [hsp, add_comm], hcard,
      by clear * - hΔ hw2_sum hδ; omega, by clear * - hw2_sum; omega,
      by clear * - hw3; omega, by clear * - hΔ hGv hδ hw2_b; omega,
      by clear * - hw3; omega, le_rfl, by clear * - hΔ hGv hδ hw2_b; omega,
      by clear * - hw2_b; omega, by clear * - hw3 hΔ hGv hδ hw2_b; omega,
      by clear * - hΔ hδ hw2_b; omega, by clear * - hΔ hδ hw2_b; omega⟩

/-- Sorted constant list characterization (`L[0] = L[n - 1]`). -/
private lemma h2_sorted_const_eq {L : List ℕ} (hs : L.Pairwise (· ≤ ·))
    (hne : L ≠ []) (heq : L[0]'(List.length_pos_of_ne_nil hne) = L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) :
    (∀ x ∈ L, x = L[0]'(List.length_pos_of_ne_nil hne)) ∧
    ∀ k ≤ L.length, minSum L k = k * L[0]'(List.length_pos_of_ne_nil hne) ∧
      maxSum L k = k * L[0]'(List.length_pos_of_ne_nil hne) := by
  set c := L[0]'(List.length_pos_of_ne_nil hne)
  have hall : ∀ x ∈ L, x = c := fun x hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have h1 := list_getElem_mono_of_pairwise hs (by omega : 0 ≤ i) hi
    have h2 := list_getElem_mono_of_pairwise hs (by omega : i ≤ L.length - 1) (by omega)
    omega
  refine ⟨hall, fun k hk => ?_⟩
  have h1 : minSum L k = k * c := by
    have hle := list_sum_le_length_mul (L := L.take k) (a := c)
      (fun x hx => by rw [hall x (List.mem_of_mem_take hx)])
    have hge := list_length_mul_le_sum (L := L.take k) (a := c)
      (fun x hx => by rw [hall x (List.mem_of_mem_take hx)])
    have hlen : (L.take k).length = k := by simp [List.length_take]; omega
    simp only [minSum, hlen] at hle hge ⊢; omega
  have h2 : maxSum L k = k * c := by
    have hle := list_sum_le_length_mul (L := L.drop (L.length - k)) (a := c)
      (fun x hx => by rw [hall x (List.mem_of_mem_drop hx)])
    have hge := list_length_mul_le_sum (L := L.drop (L.length - k)) (a := c)
      (fun x hx => by rw [hall x (List.mem_of_mem_drop hx)])
    have hlen : (L.drop (L.length - k)).length = k := by simp [List.length_drop]; omega
    simp only [maxSum, hlen] at hle hge ⊢; omega
  exact ⟨h1, h2⟩

/-- Direct subset extraction for `minSum` and `maxSum` (zero gap condition needed). -/
private lemma h2_minSum_split (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s2.card = k ∧ s2.sum = minSum L k := by
  refine ⟨((L.drop k : List ℕ) : Multiset ℕ), ((L.take k : List ℕ) : Multiset ℕ), ?_, ?_, ?_⟩
  · rw [add_comm, Multiset.coe_add, List.take_append_drop]
  · simp [List.length_take]; omega
  · simp [minSum]

/-- Helper for `h2_const_vs_list_at_k`: try a single `d2` in `[lo, hi]` with gap `G = v - 2`
    (for `need_ne = false`, avoiding `(1, 1)` on both sides). -/
private lemma h2_const_try_d2_no_ne {Lc : List ℕ} {a w v sb sc k kc d2 : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hw2_lo : sb + k * a + 1 ≤ d2) (hw2_hi : d2 ≤ sb + k * a + w - 1)
    (hv2_lo : sc + minSum Lc kc + 1 ≤ d2) (hv2_hi : d2 ≤ sc + maxSum Lc kc + v - 1)
    (hnot11_2 : d2 - sb - k * a = 1 → sc + minSum Lc kc + 2 ≤ d2)
    (hcan :
      let w2 := d2 - sb - k * a
      let w1 := w - w2
      let Ac := max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1))
      let Bc := min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1))
      Ac ≤ Bc ∧ (Ac ≤ minSum Lc kc ∨ maxSum Lc kc ≤ Bc ∨ v - 2 ≤ Bc - Ac + 1)) :
    ∃ (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set w2 := d2 - sb - k * a
  set w1 := w - w2
  set Ac := max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1))
  set Bc := min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1))
  have hAc_def : Ac = max (minSum Lc kc) (d2 - sc - (if w1 = 1 then v - 2 else v - 1)) := rfl
  have hBc_def : Bc = min (maxSum Lc kc) (d2 - sc - (if w2 = 1 then 2 else 1)) := rfl
  have hmn_le_Bc : minSum Lc kc ≤ Bc := le_trans (hAc_def ▸ le_max_left _ _) hcan.1
  have hAc_le_mx : Ac ≤ maxSum Lc kc := le_trans hcan.1 (hBc_def ▸ min_le_left _ _)
  rcases discrete_ivt_sorted hsc hgc hkc hcan.1 hmn_le_Bc hAc_le_mx hcan.2 with
    ⟨c2, c1, hsp, hcd, hlo, hhi⟩
  have hlo1 : minSum Lc kc ≤ c2.sum := le_trans (hAc_def ▸ le_max_left _ _) hlo
  have hlo2 : d2 - sc - (if w1 = 1 then v - 2 else v - 1) ≤ c2.sum :=
    le_trans (hAc_def ▸ le_max_right _ _) hlo
  have hhi1 : c2.sum ≤ maxSum Lc kc := le_trans hhi (hBc_def ▸ min_le_left _ _)
  have hhi2 : c2.sum ≤ d2 - sc - (if w2 = 1 then 2 else 1) :=
    le_trans hhi (hBc_def ▸ min_le_right _ _)
  have hw1_def : w1 = w - w2 := rfl
  have hw2_def : w2 = d2 - sb - k * a := rfl
  refine ⟨c1, c2, w1, w2, v - (d2 - sc - c2.sum), d2 - sc - c2.sum,
    by rw [hsp, add_comm], hcd,
    by clear * - hw2_lo hw2_def; omega,
    by clear * - hlo1 hhi2 hv2_lo hv3; split_ifs at hhi2 <;> omega,
    by clear * - hw2_lo hw2_hi hw3 hw1_def hw2_def; omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hw2_lo hw2_hi hw3 hw1_def hw2_def; omega,
    by clear * - hw2_lo hw2_def; omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw3 hv3; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw2_lo hw2_hi hw3 hv3 hw1_def hw2_def; split_ifs at hlo2 hhi2 <;> omega,
    by clear * - hlo1 hlo2 hhi1 hhi2 hv2_lo hv2_hi hw2_lo hw2_hi hw3 hv3 hw1_def hw2_def hnot11_2; split_ifs at hlo2 hhi2 <;> omega⟩

/-- Universal `need_ne = true` solver at fixed `k, kc` when `mnc < mxc` OR `sb + k * a ≠ sc + mnc`!
    Returns EITHER a valid solution with `w2 ≠ v2`, OR an explicit boundary obstruction! -/
private lemma h2_const_at_k_ne_of_fixed {Lc : List ℕ} {a w v sb sc k kc d2_lo d2_hi : ℕ}
    (_hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hne_s : sb + k * a ≠ sc + minSum Lc kc)
    (hlo_le_hi : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) ≤
      min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)))
    (hnot_pt11 :
      max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) =
        min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)) →
      let d2 := max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1))
      ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + minSum Lc kc + v - 1)) :
    ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 ∧ w2 ≠ v2 := by
  obtain ⟨lo, hlo_def⟩ : ∃ x, x = max d2_lo (max (sb + k * a + 1) (sc + minSum Lc kc + 1)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_def⟩ : ∃ x, x = min d2_hi (min (sb + k * a + w - 1) (sc + minSum Lc kc + v - 1)) := ⟨_, rfl⟩
  rw [← hlo_def, ← hhi_def] at hlo_le_hi hnot_pt11
  have hlo_b : d2_lo ≤ lo ∧ sb + k * a + 1 ≤ lo ∧ sc + minSum Lc kc + 1 ≤ lo := by
    rw [hlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hhi_b : hi ≤ d2_hi ∧ hi ≤ sb + k * a + w - 1 ∧ hi ≤ sc + minSum Lc kc + v - 1 := by
    rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  rcases h2_minSum_split Lc hkc with ⟨c1, c2, hsp, hcd, hs⟩
  have hlo_ok : ¬ (lo = sb + k * a + w - 1 ∧ lo = sc + minSum Lc kc + v - 1) := by
    by_cases heq : lo = hi
    · exact hnot_pt11 heq
    · intro h2; clear * - heq hlo_le_hi hhi_b h2; omega
  refine ⟨lo, c1, c2, w - (lo - sb - k * a), lo - sb - k * a,
    v - (lo - sc - minSum Lc kc), lo - sc - minSum Lc kc,
    by clear * - hlo_b; omega, by clear * - hlo_le_hi hhi_b; omega, hsp, hcd,
    by clear * - hlo_b; omega, by clear * - hlo_b hs; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hw3; omega, by clear * - hlo_b hlo_le_hi hhi_b hv3; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hw3; omega, by clear * - hlo_b; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hv3; omega, by clear * - hlo_b; omega,
    by clear * - hlo_b hlo_le_hi hhi_b hlo_ok hw3 hv3; omega,
    by clear * - hlo_b hne_s; omega, by clear * - hlo_b hne_s; omega⟩

/-- Key `w2 = 1` / `mnc` / `mxc` `need_ne = true` solver at fixed `k, kc` when `lo ≤ hi`:
    if `lo = sb + k * a + 1` (so `w2 = 1`!), then `forb = d2 - sc - 1 > Bc`, so `discrete_ivt_sorted`
    with `maxGapOk (v - 2) Lc` succeeds AUTOMATICALLY (zero `w2 = v2` conflict!) provided
    `d2 = sb + k * a + 1 > sc + minSum Lc kc + 1`! -/
private lemma h2_const_at_k_ne_w2_one {Lc : List ℕ} {a w v sb sc k kc d2_lo d2_hi : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hkc : kc ≤ Lc.length)
    (hd2_lo : d2_lo ≤ sb + k * a + 1) (hd2_hi : sb + k * a + 1 ≤ d2_hi)
    (hmn_lt : sc + minSum Lc kc + 2 ≤ sb + k * a + 1)
    (hmx_ge : sb + k * a + 1 ≤ sc + maxSum Lc kc + v - 1) :
    ∃ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lc : Multiset ℕ) = c1 + c2 ∧ c2.card = kc ∧
      w2 + sb + k * a = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 ∧ w2 ≠ v2 := by
  set d2 := sb + k * a + 1
  have hrun := h2_const_try_d2_no_ne (a := a) (w := w) (v := v) (sb := sb) (sc := sc) (k := k)
    (kc := kc) (d2 := d2) hsc hgc hw3 hv3 hkc
    (by omega) (by omega) (by omega) (by omega)
    (fun _ => by clear * - hmn_lt d2; omega)
    (by
      dsimp only
      have hw2_1 : d2 - sb - k * a = 1 := by omega
      have hw1_ge2 : w - 1 ≠ 1 := by omega
      simp only [hw2_1, hw1_ge2, ↓reduceIte]
      have hAc_le : max (minSum Lc kc) (d2 - sc - (v - 1)) ≤ min (maxSum Lc kc) (d2 - sc - 2) := by
        have := minSum_le_maxSum hsc hkc; omega
      refine ⟨hAc_le, ?_⟩
      by_cases h1 : max (minSum Lc kc) (d2 - sc - (v - 1)) ≤ minSum Lc kc
      · left; exact h1
      · by_cases h2 : maxSum Lc kc ≤ min (maxSum Lc kc) (d2 - sc - 2)
        · right; left; exact h2
        · right; right; omega)
  rcases hrun with ⟨c1, c2, w1, w2, v1, v2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨d2, c1, c2, w1, w2, v1, v2, hd2_lo, hd2_hi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    by clear * - h3 h12 d2; omega⟩

/-- Master `const_vs_list` crossing lemma: given `ok_u(klo)` and `ok_l(khi)` on `[klo, khi]`,
    finds the maximal `k ∈ [klo, khi]` with `ok_u(k)` and proves EITHER `lo ≤ hi` at `k`,
    OR `k < khi` with exact crossing-gap inequalities (forcing `(v - Lc[0]) + (w - a) ≤ 2`
    whenever `d2_lo ≤ sb + k * a + w - 1` and `sb + (k + 1) * a + 1 ≤ d2_hi` and `sc + minSum Lc kc + 1 ≤ d2_hi`). -/
private lemma h2_const_find_k {Lc : List ℕ} {a w v sb sc target klo khi d2_lo d2_hi : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hklo_hi : klo ≤ khi) (_hkhi_T : khi ≤ target) (hklo_L : target - klo ≤ Lc.length)
    (_hd_le : d2_lo ≤ d2_hi)
    (hok_u_lo : max d2_lo (sb + klo * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - klo) + v - 1))
    (hok_l_hi : max d2_lo (sc + minSum Lc (target - khi) + 1) ≤ min d2_hi (sb + khi * a + w - 1)) :
    ∃ k, klo ≤ k ∧ k ≤ khi ∧
      max d2_lo (sb + k * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - k) + v - 1) ∧
      (max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
        min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1)) ∨
       (k < khi ∧
        min d2_hi (sc + maxSum Lc (target - (k + 1)) + v - 1) < max d2_lo (sb + (k + 1) * a + 1) ∧
        min d2_hi (sb + k * a + w - 1) < max d2_lo (sc + minSum Lc (target - k) + 1))) := by
  let P : ℕ → Prop := fun k =>
    max d2_lo (sb + k * a + 1) ≤ min d2_hi (sc + maxSum Lc (target - k) + v - 1)
  rcases exists_max_below (P := P) hklo_hi hok_u_lo with ⟨k, hkl, hkh, hPk, hmax⟩
  refine ⟨k, hkl, hkh, hPk, ?_⟩
  by_cases hov : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
      min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1))
  · exact Or.inl hov
  · right
    have hmn_le : minSum Lc (target - k) ≤ maxSum Lc (target - k) :=
      minSum_le_maxSum hsc (by clear * - hkl hklo_L; omega)
    have hPk1 : d2_lo ≤ d2_hi ∧ d2_lo ≤ sc + maxSum Lc (target - k) + v - 1 ∧
        sb + k * a + 1 ≤ d2_hi ∧ sb + k * a + 1 ≤ sc + maxSum Lc (target - k) + v - 1 := by
      dsimp only [P] at hPk
      exact ⟨le_trans (le_max_left _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_left _ _) (le_trans hPk (min_le_right _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_right _ _))⟩
    have hfail_l : min d2_hi (sb + k * a + w - 1) < max d2_lo (sc + minSum Lc (target - k) + 1) := by
      by_contra hge
      have hle' := not_lt.mp hge
      have ha1 : d2_lo ≤ sb + k * a + w - 1 := le_trans (le_max_left _ _) (le_trans hle' (min_le_right _ _))
      have ha2 : sc + minSum Lc (target - k) + 1 ≤ d2_hi := le_trans (le_max_right _ _) (le_trans hle' (min_le_left _ _))
      have ha3 : sc + minSum Lc (target - k) + 1 ≤ sb + k * a + w - 1 :=
        le_trans (le_max_right _ _) (le_trans hle' (min_le_right _ _))
      have hle_sb : sb + k * a + 1 ≤ sb + k * a + w - 1 := by clear * - hw2; omega
      have hle_sc : sc + minSum Lc (target - k) + 1 ≤ sc + maxSum Lc (target - k) + v - 1 := by
        clear * - hmn_le hv2; omega
      have hcov : max d2_lo (max (sb + k * a + 1) (sc + minSum Lc (target - k) + 1)) ≤
          min d2_hi (min (sb + k * a + w - 1) (sc + maxSum Lc (target - k) + v - 1)) :=
        max_le (le_min hPk1.1 (le_min ha1 hPk1.2.1))
          (max_le (le_min hPk1.2.2.1 (le_min hle_sb hPk1.2.2.2))
            (le_min ha2 (le_min ha3 hle_sc)))
      exact hov hcov
    have hk_lt : k < khi := by
      by_contra hge
      have hkeq : k = khi := by clear * - hge hkh; omega
      rw [hkeq] at hfail_l
      exact absurd hok_l_hi (not_le_of_gt hfail_l)
    have hfail_u := lt_of_not_ge (hmax hk_lt)
    exact ⟨hk_lt, hfail_u, hfail_l⟩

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

/-- Whenever `|b2.sum - c2.sum| = 1`, `(b2 + c2).gcd = 1` automatically (no `{M, y}` needed). -/
private lemma h2_hasR1Edge_h0_of_diff_one {d2 w2 v2 : ℕ} {b2 c2 : Multiset ℕ}
    (hw1 : 1 ≤ w2) (hv1 : 1 ≤ v2)
    (hb2 : ∀ x ∈ b2, 2 ≤ x) (hc2 : ∀ y ∈ c2, 2 ≤ y)
    (hbs : w2 + b2.sum = d2) (hcs : v2 + c2.sum = d2)
    (hdiff : b2.sum + 1 = c2.sum ∨ c2.sum + 1 = b2.sum) :
    HasR1Edge d2 (b2.card + c2.card + 1) (w2 ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
  have hwv : w2 ≠ v2 := by omega
  have hg1 : (b2 + c2).gcd = 1 := by
    have hgb : (b2 + c2).gcd ∣ b2.sum :=
      Multiset.dvd_sum (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
    have hgc : (b2 + c2).gcd ∣ c2.sum :=
      Multiset.dvd_sum (fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
    rcases hdiff with h | h
    · rw [← h] at hgc; exact Nat.dvd_one.mp ((Nat.dvd_add_right hgb).mp hgc)
    · rw [← h] at hgb; exact Nat.dvd_one.mp ((Nat.dvd_add_right hgc).mp hgb)
  exact h2_hasR1Edge_h0_of_2g_le_M hw1 hv1 hwv le_rfl hb2 hc2 hbs hcs (by rw [hg1])

/-- Universal `+1 opWB(x, z)` bridge for equal-sum `b2.sum = c2.sum` (`3 ≤ x < z`, `x ∈ b2`, `z ∈ c2`):
    produces `ex + (c2.erase z).sum = (b2.erase x).sum + 1`, hence `gcd = 1` unconditionally! -/
private lemma h2_eq_bridge_opWB {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hx3 : 3 ≤ x) (hxz : x < z) (ht_s : x - 3 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := b2.erase x
  set c2' := c2.erase z
  set ex := z - x + 1
  have hb2_eq : b2 = x ::ₘ b2' := (Multiset.cons_erase hx_in).symm
  have hc2_eq : c2 = z ::ₘ c2' := (Multiset.cons_erase hz_in).symm
  have hb2'_c : b2'.card + 1 = b2.card := by
    have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
  have hc2'_c : c2'.card + 1 = c2.card := by
    have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
  have hb2'_s : b2'.sum + x = b2.sum := by
    have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
  have hc2'_s : c2'.sum + z = c2.sum := by
    have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
  have hb2'_2 : ∀ u ∈ b2', 2 ≤ u := fun u hu => hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
  have hc2'_2 : ∀ u ∈ c2', 2 ≤ u := fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu)
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum hb2'_2
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum hc2'_2
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  have hdiff : b2'.sum + 1 = (ex ::ₘ c2').sum := by
    rw [Multiset.sum_cons]; dsimp only [ex]; clear * - hb2'_s hc2'_s heq_sum hxz; omega
  set d2 := b2'.sum + 2
  have hd2_lo : f2 - 1 ≤ d2 := by
    have : b2'.sum + 1 = ex + c2'.sum := by simpa [Multiset.sum_cons] using hdiff
    dsimp only [d2, ex] at this ⊢
    clear * - this h2b2' h2c2' hb2'_c hc2'_c hcard2 hxz hf2; omega
  have hd2_hi : d2 ≤ f2 - 1 + (s - (x - 3)) := by
    dsimp only [d2]
    clear * - hb2'_s hb_sum hc_sum heq_sum h2b1 h2c1 hcard1 hw3 hv3 hpqs ht_s hx3 hf1 hf2; omega
  have ht2 : HasR1Edge d2 (f2 - 1) (2 ::ₘ b2') (1 ::ₘ ex ::ₘ c2') 2 1 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 2) (v2 := 1)
      (b2 := b2') (c2 := ex ::ₘ c2') (by omega) le_rfl hb2'_2
      (fun u hu => by
        rcases Multiset.mem_cons.mp hu with rfl | hu'
        · dsimp only [ex]; clear * - hxz; omega
        · exact hc2'_2 u hu')
      (by dsimp only [d2]; omega) (by dsimp only [d2]; clear * - hdiff; omega) (Or.inl hdiff)
    rwa [show b2'.card + (ex ::ₘ c2').card + 1 = f2 - 1 by
      simp only [Multiset.card_cons]; clear * - hb2'_c hc2'_c hcard2 hf2; omega] at hr
  have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := x) (y0 := z)
    (w := w) (v := v) (w1 := w - 2) (w2 := 2) (v1 := v - 1) (v2 := 1) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hx3 (by omega) ht_s hd2_lo hd2_hi
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hb2'_s hw3 hx3; omega)
    (by dsimp only [d2]; clear * - hc_sum hb2'_s heq_sum hv3 hx3; omega)
    hcard1 ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb2_eq]; simp only [Multiset.add_cons]
  · rw [hc2_eq]; simp only [Multiset.add_cons]

/-- Symmetric `+1 opWB(z, x)` bridge (`3 ≤ z < x`, `x ∈ b2`, `z ∈ c2`). -/
private lemma h2_eq_bridge_opWB_swap {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hz3 : 3 ≤ z) (hzx : z < x) (ht_s : z - 3 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z :=
  h2_swap_bc (h2_eq_bridge_opWB hf1 hf2 hs1 hpqs hv3 hw3 hz3 hzx ht_s
    hc1_2 hc2_2 hb1_2 hb2_2 hz_in hx_in (by omega) (by omega) heq_sum.symm hc_sum hb_sum)

/-- Universal `+1 opWW(z, x)` bridge for equal-sum `b2.sum = c2.sum` (`2 ≤ z`, `z + 3 ≤ x`,
    `x ∈ b2`, `z ∈ c2`): `ex = x - z - 1 ≥ 2`, `sC_ww = sB_ww + 1`, hence `gcd = 1`! -/
private lemma h2_eq_bridge_opWW {d f1 f2 s w v x z : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hz2 : 2 ≤ z) (hzx : z + 3 ≤ x) (ht_s : z - 2 ≤ s)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hx_in : x ∈ b2) (hz_in : z ∈ c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := b2.erase x
  set c2' := c2.erase z
  set ex := x - z - 1
  have hb2_eq : b2 = x ::ₘ b2' := (Multiset.cons_erase hx_in).symm
  have hc2_eq : c2 = z ::ₘ c2' := (Multiset.cons_erase hz_in).symm
  have hb2'_c : b2'.card + 1 = b2.card := by
    have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
  have hc2'_c : c2'.card + 1 = c2.card := by
    have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
  have hb2'_s : b2'.sum + x = b2.sum := by
    have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
  have hc2'_s : c2'.sum + z = c2.sum := by
    have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
  have hb2'_2 : ∀ u ∈ b2', 2 ≤ u := fun u hu => hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
  have hc2'_2 : ∀ u ∈ c2', 2 ≤ u := fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu)
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum hb2'_2
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum hc2'_2
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  have hdiff : (ex ::ₘ b2').sum + 1 = c2'.sum := by
    rw [Multiset.sum_cons]; dsimp only [ex]; clear * - hb2'_s hc2'_s heq_sum hzx; omega
  set d2 := c2'.sum + 1
  have hd2_lo : f2 - 1 ≤ d2 := by
    have : ex + b2'.sum + 1 = c2'.sum := by simpa [Multiset.sum_cons] using hdiff
    dsimp only [d2, ex] at this ⊢
    clear * - this h2b2' h2c2' hb2'_c hc2'_c hcard2 hzx hf2; omega
  have hd2_hi : d2 ≤ f2 - 1 + (s - (z - 2)) := by
    dsimp only [d2]
    clear * - hc2'_s hb_sum hc_sum heq_sum h2b1 h2c1 hcard1 hw3 hv3 hpqs ht_s hz2 hf1 hf2; omega
  have ht2 : HasR1Edge d2 (f2 - 1) (2 ::ₘ ex ::ₘ b2') (1 ::ₘ c2') 2 1 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 2) (v2 := 1)
      (b2 := ex ::ₘ b2') (c2 := c2') (by omega) le_rfl
      (fun u hu => by
        rcases Multiset.mem_cons.mp hu with rfl | hu'
        · dsimp only [ex]; clear * - hzx; omega
        · exact hb2'_2 u hu')
      hc2'_2 (by dsimp only [d2]; clear * - hdiff; omega) (by dsimp only [d2]; omega) (Or.inl hdiff)
    rwa [show (ex ::ₘ b2').card + c2'.card + 1 = f2 - 1 by
      simp only [Multiset.card_cons]; clear * - hb2'_c hc2'_c hcard2 hf2; omega] at hr
  have hgl := h2_opWW_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := z) (y0 := x)
    (w := w) (v := v) (w1 := w - 2) (w2 := 2) (v1 := v - 1) (v2 := 1) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hz2 (by omega) ht_s hd2_lo hd2_hi
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hc2'_s heq_sum hw3 hz2; omega)
    (by dsimp only [d2]; clear * - hc_sum hc2'_s hv3 hz2; omega)
    hcard1 ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb2_eq]; simp only [Multiset.add_cons]
  · rw [hc2_eq]; simp only [Multiset.add_cons]

/-- Shared overlap solver for `const a^rb` (vertex `w`, `a ≤ w`) vs sorted `L` (vertex `v`)
    with forced `{M, y}` (`bf, cf`, `M ∈ bf + cf`, `y ∈ bf + cf`, `¬ M ∣ y`):
    returns EITHER a complete realization OR exact `FIXED_EQ` (`sb + k * a = sc + minSum L kc`). -/
private lemma h2_const_overlap_my {d f1 f2 s M y a w v rb k kc : ℕ}
    {L : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hsL : L.Pairwise (· ≤ ·))
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_cf_card : bf.card + cf.card = 2)
    (ha_M : M ≤ a) (_ha_w : a ≤ w) (hL_M : ∀ z ∈ L, M ≤ z) (hL_v : ∀ z ∈ L, z ≤ v)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_sum : bf.sum + rb * a + w = d) (hc_sum : cf.sum + L.sum + v = d)
    (hcard : rb + L.length = f1 + f2 - 6)
    (hk_le : k ≤ rb) (hkc_le : kc ≤ L.length) (hkkc : k + kc = f2 - 3)
    (hov : max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k * a + 1) (cf.sum + minSum L kc + 1)) ≤
      min (f2 + s) (min (bf.sum + k * a + w - 1) (cf.sum + maxSum L kc + v - 1))) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + Multiset.replicate rb a) ∧
      fullCycleType Z = v ::ₘ (cf + (L : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (bf.sum + k * a = cf.sum + minSum L kc) := by
  obtain ⟨sb, hsb_def⟩ : ∃ x, x = bf.sum := ⟨_, rfl⟩
  obtain ⟨sc, hsc_def⟩ : ∃ x, x = cf.sum := ⟨_, rfl⟩
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max f2 (max (sb + 1) (sc + 1)) := ⟨_, rfl⟩
  rw [← hsb_def, ← hsc_def, ← hDlo_def] at hov
  have hDlo_b : f2 ≤ Dlo ∧ sb + 1 ≤ Dlo ∧ sc + 1 ≤ Dlo ∧ (Dlo = f2 ∨ Dlo = sb + 1 ∨ Dlo = sc + 1) := by
    rw [hDlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), by omega⟩
  have hsb_sc5 : 5 ≤ sb + sc := by
    have hM_er : bf + cf = M ::ₘ (bf + cf).erase M := (Multiset.cons_erase hM_in).symm
    have hy_in_er : y ∈ (bf + cf).erase M := (Multiset.mem_erase_of_ne (by omega)).mpr hy_in
    have hy_er : (bf + cf).erase M = y ::ₘ ((bf + cf).erase M).erase y := (Multiset.cons_erase hy_in_er).symm
    have h1 : M + y ≤ (bf + cf).sum := by
      rw [hM_er, hy_er, Multiset.sum_cons, Multiset.sum_cons]; omega
    rw [Multiset.sum_add] at h1; clear * - h1 hsb_def hsc_def hM2 hMy; omega
  have hL_ge2 : ∀ z ∈ L, 2 ≤ z := fun z hz => le_trans hM2 (hL_M z hz)
  have hgL : maxGapOk (v - 2) L := fun i hi => by
    have := hL_ge2 (L[i]'(by omega)) (List.getElem_mem (by omega))
    have := hL_v (L[i + 1]'hi) (List.getElem_mem hi); omega
  have hfinish : ∀ (d2 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      Dlo ≤ d2 → d2 ≤ f2 + s → (L : Multiset ℕ) = c1 + c2 → c2.card = kc →
      w2 + sb + k * a = d2 → v2 + sc + c2.sum = d2 →
      w1 + w2 = w → v1 + v2 = v →
      1 ≤ w1 → 1 ≤ w2 → 1 ≤ v1 → 1 ≤ v2 →
      3 ≤ w1 + v1 → w2 ≠ v2 →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (bf + Multiset.replicate rb a) ∧
        fullCycleType Z = v ::ₘ (cf + (L : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z :=
    fun d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne => by
      set b1' := Multiset.replicate (rb - k) a
      set b2' := Multiset.replicate k a
      have hspb : Multiset.replicate rb a = b1' + b2' := by
        dsimp only [b1', b2']; rw [← Multiset.replicate_add]; congr 1; clear * - hk_le; omega
      have hb2_s : b2'.sum = k * a := by simp [b2', Multiset.sum_replicate, smul_eq_mul]
      have hb1_s : b1'.sum = (rb - k) * a := by simp [b1', Multiset.sum_replicate, smul_eq_mul]
      have hrb_mul : (rb - k) * a + k * a = rb * a := by rw [← Nat.add_mul]; congr 1; clear * - hk_le; omega
      have hc_s_eq : c1.sum + c2.sum = L.sum := by
        have := congrArg Multiset.sum hsp; simp only [Multiset.sum_coe, Multiset.sum_add] at this; clear * - this; omega
      have hc_c_eq : c1.card + c2.card = L.length := by
        have := congrArg Multiset.card hsp; simp only [Multiset.coe_card, Multiset.card_add] at this; clear * - this; omega
      have h2g : 2 * ((bf + b2') + (cf + c2)).gcd ≤ M := by
        apply h2_two_mul_gcd_le_of_nondiv hM2 _ _ hndvd
        · rcases Multiset.mem_add.mp hM_in with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
        · rcases Multiset.mem_add.mp hy_in with h1 | h2
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
      have ht2 : HasR1Edge d2 f2 (w2 ::ₘ (bf + b2')) (v2 ::ₘ (cf + c2)) w2 v2 := by
        have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2) (w := w2) (v := v2) (M := M)
          (br := bf + b2') (cr := cf + c2) hw2 hv2 hne hM2
          (fun x hx => by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · exact hbf_M x h1
            · rw [(Multiset.mem_replicate.mp h2).2]; exact ha_M)
          (fun z hz => by
            rcases Multiset.mem_add.mp hz with h1 | h2
            · exact hcf_M z h1
            · exact hL_M z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inr h2))))
          (by simp only [Multiset.sum_add, hb2_s, ← hsb_def]; clear * - hwb; omega)
          (by simp only [Multiset.sum_add, ← hsc_def]; clear * - hvc; omega) h2g
        rwa [show (bf + b2').card + (cf + c2).card + 1 = f2 by
          simp only [Multiset.card_add, b2', Multiset.card_replicate]; clear * - hbf_cf_card hcd hkkc hf2; omega] at hr
      have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := w) (v := v)
        (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
        (b1 := b1') (b2 := bf + b2') (c1 := c1) (c2 := cf + c2)
        hf1 hf2 hs1 hpqs (le_trans hDlo_b.1 hd1) hd2 hw1 hw2 hv1 hv2 hww hvv hwv1
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hM2 ha_M; omega)
        (fun z hz => by have := hL_M z (Multiset.mem_coe.mp (hsp ▸ Multiset.mem_add.mpr (Or.inl hz))); clear * - this hM2; omega)
        (by rw [hb1_s]; clear * - hwb hsb_def hb_sum hrb_mul hww; omega)
        (by clear * - hvc hsc_def hc_sum hc_s_eq hvv; omega)
        (by simp only [Multiset.card_cons, b1', Multiset.card_replicate]; clear * - hc_c_eq hcd hcard hk_le hkkc hf1 hf2; omega) ht2
      refine h2_real_cast rfl rfl ?_ ?_ hgl
      · rw [hspb]; congr 1; ac_rfl
      · rw [hsp]; congr 1; ac_rfl
  have hov_b : Dlo ≤ f2 + s ∧ Dlo ≤ sb + k * a + w - 1 ∧ Dlo ≤ sc + maxSum L kc + v - 1 ∧
      sb + k * a + 1 ≤ f2 + s ∧ sb + k * a + 1 ≤ sc + maxSum L kc + v - 1 ∧
      sc + minSum L kc + 1 ≤ f2 + s ∧ sc + minSum L kc + 1 ≤ sb + k * a + w - 1 := by
    refine ⟨le_trans (le_max_left _ _) (le_trans hov (min_le_left _ _)),
      le_trans (le_max_left _ _) (le_trans hov (le_trans (min_le_right _ _) (min_le_left _ _))),
      le_trans (le_max_left _ _) (le_trans hov (le_trans (min_le_right _ _) (min_le_right _ _))),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov (min_le_left _ _)),
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov (le_trans (min_le_right _ _) (min_le_right _ _))),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov (min_le_left _ _)),
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
  have h2ka : 2 * k ≤ k * a := by
    have : 2 ≤ a := le_trans hM2 ha_M
    nlinarith only [this]
  have h2mnc : 2 * kc ≤ minSum L kc := minSum_ge_two_mul hL_ge2 hkc_le
  by_cases hlt_mn : sc + minSum L kc + v - 1 < sb + k * a + 1
  · have hDlo_le_sb : Dlo ≤ sb + k * a + 1 := by
      rcases hDlo_b.2.2.2 with h | h | h <;> (clear * - h hlt_mn h2ka h2mnc hsb_sc5 hkkc hv3; omega)
    rcases h2_const_at_k_ne_w2_one hsL hgL hw3 hv3 hkc_le hDlo_le_sb hov_b.2.2.2.1
        (by clear * - hlt_mn hv3; omega) hov_b.2.2.2.2.1 with
      ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, _, hne⟩
    exact Or.inl (hfinish d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne)
  · by_cases hne_s : sb + k * a ≠ sc + minSum L kc
    · have hov_mn : max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1)) ≤
          min (f2 + s) (min (sb + k * a + w - 1) (sc + minSum L kc + v - 1)) := by
        have hDlo_le_mn : Dlo ≤ sc + minSum L kc + v - 1 := by
          rcases hDlo_b.2.2.2 with h | h | h
          · by_contra hgt
            have hka : sb + k * a + 1 ≤ sc + minSum L kc + v - 1 := by clear * - hlt_mn; omega
            clear * - h hgt hka h2ka h2mnc hsb_sc5 hkkc hw3 hv3 hwv7; omega
          · clear * - h hlt_mn hov_b hw3 hv3; omega
          · clear * - h hv3; omega
        exact max_le (le_min hov_b.1 (le_min hov_b.2.1 hDlo_le_mn))
          (max_le (le_min hov_b.2.2.2.1 (le_min (by clear * - hw3; omega) (by clear * - hlt_mn; omega)))
            (le_min hov_b.2.2.2.2.2.1 (le_min hov_b.2.2.2.2.2.2 (by clear * - hv3; omega))))
      have hnot11 : max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1)) =
            min (f2 + s) (min (sb + k * a + w - 1) (sc + minSum L kc + v - 1)) →
          let d2 := max Dlo (max (sb + k * a + 1) (sc + minSum L kc + 1))
          ¬ (d2 = sb + k * a + w - 1 ∧ d2 = sc + minSum L kc + v - 1) := by
        intro heq d2 ⟨h1, h2⟩
        have hDlo_eq : d2 = Dlo := by
          have : d2 = Dlo ∨ d2 = sb + k * a + 1 ∨ d2 = sc + minSum L kc + 1 := by dsimp only [d2]; omega
          rcases this with h | h | h
          · exact h
          · clear * - h h1 hw3; omega
          · clear * - h h2 hv3; omega
        rcases hDlo_b.2.2.2 with h | h | h
        · clear * - hDlo_eq h h1 h2 h2ka h2mnc hsb_sc5 hkkc hw3 hv3 hwv7; omega
        · clear * - hDlo_eq h h1 hw3; omega
        · clear * - hDlo_eq h h2 hv3; omega
      rcases h2_const_at_k_ne_of_fixed hsL hw3 hv3 hkc_le hne_s hov_mn hnot11 with
        ⟨d2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp, hcd, hwb, hvc, hww, hvv, hw1, hw2, hv1, hv2, hwv1, _, hne⟩
      exact Or.inl (hfinish d2 c1 c2 w1 w2 v1 v2 hd1 hd2 hsp hcd hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne)
    · right; rw [← hsb_def, ← hsc_def]; omega

-- =========================================================================
-- Section 1: Shifted Golden Crossing, Adjacent-Subset w2 != v2 Step, Piece C1
-- =========================================================================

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

private lemma h2_c1_bound {Lb Lc : List ℕ} {w v f s1 s2 : ℕ}
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hf : 4 ≤ f) (hs12 : s1 + s2 = 1)
    (hhi1 : f - 1 - s1 ≤ Lb.sum + (w - 1)) (hhi2 : f - 1 - s2 ≤ Lc.sum + (v - 1)) :
    gcMinK Lb w (f - 1 - s1) + gcMinK Lc v (f - 1 - s2) ≤ f - 3 ∧
    (gcMinK Lb w (f - 1 - s1) + gcMinK Lc v (f - 1 - s2) = f - 3 →
      f - 1 - s1 < maxSum Lb (gcMinK Lb w (f - 1 - s1)) + (w - 1) ∨
      f - 1 - s2 < maxSum Lc (gcMinK Lc v (f - 1 - s2)) + (v - 1)) := by
  set kb := gcMinK Lb w (f - 1 - s1)
  set kc := gcMinK Lc v (f - 1 - s2)
  have hspb : kb ≤ Lb.length ∧ f - 1 - s1 ≤ maxSum Lb kb + (w - 1) ∧
      ∀ k < kb, maxSum Lb k + (w - 1) < f - 1 - s1 :=
    gcMinK_spec (L := Lb) (w := w) (t := f - 1 - s1) hhi1
  have hspc : kc ≤ Lc.length ∧ f - 1 - s2 ≤ maxSum Lc kc + (v - 1) ∧
      ∀ k < kc, maxSum Lc k + (v - 1) < f - 1 - s2 :=
    gcMinK_spec (L := Lc) (w := v) (t := f - 1 - s2) hhi2
  have hkb_bd : 1 ≤ kb → 2 * (kb - 1) + (w - 1) < f - 1 - s1 := fun h1 => by
    have h1' := hspb.2.2 (kb - 1) (by omega)
    have h2' := maxSum_ge_two_mul hb2 (k := kb - 1) (by omega)
    omega
  have hkc_bd : 1 ≤ kc → 2 * (kc - 1) + (v - 1) < f - 1 - s2 := fun h1 => by
    have h1' := hspc.2.2 (kc - 1) (by omega)
    have h2' := maxSum_ge_two_mul hc2 (k := kc - 1) (by omega)
    omega
  have hle : kb + kc ≤ f - 3 := by
    by_cases hb0 : kb = 0
    · by_cases hc0 : kc = 0
      · omega
      · have := hkc_bd (by omega); omega
    · by_cases hc0 : kc = 0
      · have := hkb_bd (by omega); omega
      · have := hkb_bd (by omega); have := hkc_bd (by omega); omega
  refine ⟨hle, fun heq => ?_⟩
  by_contra hboth; push Not at hboth
  have hb_eq : maxSum Lb kb + (w - 1) = f - 1 - s1 := by omega
  have hc_eq : maxSum Lc kc + (v - 1) = f - 1 - s2 := by omega
  have hkb_t : 1 ≤ kb → 2 * kb + (w - 1) ≤ f - 1 - s1 := fun h1 => by
    have h2 := maxSum_ge_two_mul hb2 (k := kb) hspb.1; omega
  have hkc_t : 1 ≤ kc → 2 * kc + (v - 1) ≤ f - 1 - s2 := fun h1 => by
    have h2 := maxSum_ge_two_mul hc2 (k := kc) hspc.1; omega
  by_cases hb0 : kb = 0
  · have hc1 : 1 ≤ kc := by omega
    have h1 := hkc_t hc1
    have h2 : maxSum Lb 0 = 0 := by simp [maxSum]
    rw [hb0, h2, zero_add] at hb_eq; omega
  · by_cases hc0 : kc = 0
    · have hb1 : 1 ≤ kb := by omega
      have h1 := hkb_t hb1
      have h2 : maxSum Lc 0 = 0 := by simp [maxSum]
      rw [hc0, h2, zero_add] at hc_eq; omega
    · have h1 := hkb_t (by omega); have h2 := hkc_t (by omega); omega

private lemma h2_c1_step {Lb Lc : List ℕ} {w v f2 s_rem sb sc d2 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hf2 : 4 ≤ f2) (hsb_sc : sb + sc = 1)
    (hhi_b : f2 - 1 + s_rem ≤ Lb.sum + (w - 1) + sb)
    (hhi_c : f2 - 1 + s_rem ≤ Lc.sum + (v - 1) + sc)
    (hd_lo : f2 - 1 ≤ d2) (hd_lt : d2 < f2 - 1 + s_rem) :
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

/-- Universal shifted `11`-pair solver (`Piece C1`): given remaining non-constant sorted lists
    `Lb, Lc` (`∀ ≥ 2`, `max(spread) ≥ 2`, `sb + sc = 1`), proves `hlo`, `hhi`, `hstep`, `hleft_ok`,
    `hright_ok` unconditionally and produces a valid `avoid11` split for `opWB(x, x)` or `opWW(x, x + 2)`. -/
private lemma h2_c1_gc_solve {Lb Lc : List ℕ} {f1 f2 s_rem w v sb sc : ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s_rem)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v))
    (hcard : Lb.length + Lc.length = f1 + f2 - 6)
    (hsum_eq : Lb.sum + w + sb + (1 - sb) = Lc.sum + v + sc + (1 - sc))
    (hd_eq : Lb.sum + w + sb + (1 - sb) = f1 + f2 + s_rem - 2)
    (hsb_sc : sb + sc = 1) :
    ∃ (d2 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      f2 - 1 ≤ d2 ∧ d2 ≤ f2 - 1 + s_rem ∧
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = f2 - 3 ∧
      w2 + sb + b2.sum = d2 ∧ v2 + sc + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  have hw3 : 3 ≤ w := by rcases hnot_all_b with ⟨x, hx, hlt⟩; have := hb2 x hx; omega
  have hv3 : 3 ≤ v := by rcases hnot_all_c with ⟨y, hy, hlt⟩; have := hc2 y hy; omega
  have hwv7 : 7 ≤ w + v := by
    rcases hsp2 with ⟨x, hx, h2⟩ | ⟨y, hy, h2⟩
    · have := hb2 x hx; omega
    · have := hc2 y hy; omega
  have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => le_trans (by decide : 1 ≤ 2) (hb2 x hx)
  have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide : 1 ≤ 2) (hc2 y hy)
  have hgb : maxGapOk (w - 2) Lb := fun i hi => by
    have := hb2 (Lb[i]'(by omega)) (List.getElem_mem (by omega))
    have := hble (Lb[i + 1]'hi) (List.getElem_mem hi); omega
  have hgc : maxGapOk (v - 2) Lc := fun i hi => by
    have := hc2 (Lc[i]'(by omega)) (List.getElem_mem (by omega))
    have := hcle (Lc[i + 1]'hi) (List.getElem_mem hi); omega
  have hhi_b : f2 - 1 + s_rem ≤ Lb.sum + (w - 1) + sb := by
    clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hw3 hv3; omega
  have hhi_c : f2 - 1 + s_rem ≤ Lc.sum + (v - 1) + sc := by
    clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hw3 hv3; omega
  have hb_lo := h2_c1_bound hb2 hc2 hw3 hv3 hwv7 hf2 (s1 := sb) (s2 := sc) hsb_sc (by omega) (by omega)
  have hb_hi := h2_c1_bound hb2 hc2 hw3 hv3 hwv7 hf1 (s1 := 1 - sb) (s2 := 1 - sc) (by omega)
    (by clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hw3; omega)
    (by clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hv3; omega)
  have hmax_b : gcMaxK Lb w (f2 - 1 + s_rem - sb) = Lb.length - gcMinK Lb w (f1 - 1 - (1 - sb)) := by
    unfold gcMaxK; congr 2; clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1; omega
  have hmax_c : gcMaxK Lc v (f2 - 1 + s_rem - sc) = Lc.length - gcMinK Lc v (f1 - 1 - (1 - sc)) := by
    unfold gcMaxK; congr 2; clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1; omega
  have hsp_b_hi1 := (gcMinK_spec (L := Lb) (w := w) (t := f1 - 1 - (1 - sb))
    (by clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hw3; omega)).1
  have hsp_c_hi1 := (gcMinK_spec (L := Lc) (w := v) (t := f1 - 1 - (1 - sc))
    (by clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1 hv3; omega)).1
  have hright_ok : gcMaxK Lb w (f2 - 1 + s_rem - sb) + gcMaxK Lc v (f2 - 1 + s_rem - sc) = f2 - 3 →
      minSum Lb (gcMaxK Lb w (f2 - 1 + s_rem - sb)) + 1 < f2 - 1 + s_rem - sb ∨
      minSum Lc (gcMaxK Lc v (f2 - 1 + s_rem - sc)) + 1 < f2 - 1 + s_rem - sc ∨
      (f2 - 1 < f2 - 1 + s_rem ∧ f2 - 3 ≤ gcMaxK Lb w (f2 - 1 + s_rem - 1 - sb) + gcMaxK Lc v (f2 - 1 + s_rem - 1 - sc)) := by
    intro heq
    rw [hmax_b, hmax_c] at heq ⊢
    have h1 := hb_hi.2 (by clear * - heq hcard hsp_b_hi1 hsp_c_hi1 hf1 hf2; omega)
    have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - gcMinK Lb w (f1 - 1 - (1 - sb))) (by clear * - hsp_b_hi1; omega)
    have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - gcMinK Lc v (f1 - 1 - (1 - sc))) (by clear * - hsp_c_hi1; omega)
    rw [show Lb.length - (Lb.length - gcMinK Lb w (f1 - 1 - (1 - sb))) = gcMinK Lb w (f1 - 1 - (1 - sb)) by clear * - hsp_b_hi1; omega] at hcb
    rw [show Lc.length - (Lc.length - gcMinK Lc v (f1 - 1 - (1 - sc))) = gcMinK Lc v (f1 - 1 - (1 - sc)) by clear * - hsp_c_hi1; omega] at hcc
    have hsb_sum : (f1 - 1 - (1 - sb)) + (f2 - 1 + s_rem - sb) = Lb.sum + w := by
      clear * - hd_eq hsb_sc hf1 hf2 hs1; omega
    have hsc_sum : (f1 - 1 - (1 - sc)) + (f2 - 1 + s_rem - sc) = Lc.sum + v := by
      clear * - hsum_eq hd_eq hsb_sc hf1 hf2 hs1; omega
    rcases h1 with h1b | h1c
    · left; clear * - h1b hcb hsb_sum hw3; omega
    · right; left; clear * - h1c hcc hsc_sum hv3; omega
  have hhi_tot : f2 - 3 ≤ gcMaxK Lb w (f2 - 1 + s_rem - sb) + gcMaxK Lc v (f2 - 1 + s_rem - sc) := by
    rw [hmax_b, hmax_c]; have h1 := hb_hi.1; clear * - h1 hcard hsp_b_hi1 hsp_c_hi1 hf1 hf2; omega
  rcases h2_gc_shift hsb hsc hbp hcp hble hcle (Or.inr hnot_all_b) (Or.inr hnot_all_c) hgb hgc
      hw3 hv3 hwv7 (by clear * - hs1; omega) (by clear * - hf2 hsb_sc; omega) (by clear * - hf2 hsb_sc; omega)
      hhi_b hhi_c
      (fun d2 hd_lo hd_lt => h2_c1_step hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c hsp2 hw3 hv3 hf2 hsb_sc hhi_b hhi_c hd_lo hd_lt)
      hb_lo.1 hhi_tot (fun heq => (hb_lo.2 heq).imp id Or.inl) hright_ok with
    ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp1, hsp2', hcd, hwb, hvc, hww, hvv,
      hw11, hw21, hv11, hv21, hwv1, hwv2⟩
  exact ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp1, hsp2', hcd,
    by clear * - hwb hd1 hf2 hsb_sc; omega, by clear * - hvc hd1 hf2 hsb_sc; omega,
    hww, hvv, hw11, hw21, hv11, hv21, hwv1, hwv2⟩

-- =========================================================================
-- Section 5: Piece C1 Dispatcher & Piece C2 (max(spread) >= 2, both non-const)
-- =========================================================================

/-- Helper: decompose a non-constant multiset `m` (`∀ x ∈ m, 2 ≤ x`) into its maximum `w`
    and remaining ascending sorted list `L`. -/
private lemma h2_sorted_max_decomp {m : Multiset ℕ}
    (hm2 : ∀ x ∈ m, 2 ≤ x) (hnc : ∃ u ∈ m, ∃ v ∈ m, u < v) :
    ∃ (L : List ℕ) (w : ℕ),
      L.Pairwise (· ≤ ·) ∧ m = w ::ₘ (L : Multiset ℕ) ∧
      (∀ x ∈ L, 2 ≤ x) ∧ (∀ x ∈ L, x ≤ w) ∧
      (∃ x ∈ L, x < w) ∧
      ((∃ u ∈ m, ∃ v ∈ m, u + 2 ≤ v) → ∃ x ∈ L, x + 2 ≤ w) := by
  set Bs := m.sort (· ≤ ·)
  have hBs_perm : (Bs : Multiset ℕ) = m := Multiset.sort_eq m (· ≤ ·)
  have hBs_sort : Bs.Pairwise (· ≤ ·) := Multiset.pairwise_sort m (· ≤ ·)
  have hm_c2 : 2 ≤ m.card := by
    rcases hnc with ⟨u, hu, v, hv, huv⟩
    have h2 : v ∈ m.erase u := (Multiset.mem_erase_of_ne (by omega)).mpr hv
    have h3 : 1 ≤ (m.erase u).card := Multiset.card_pos_iff_exists_mem.mpr ⟨v, h2⟩
    have h4 : (m.erase u).card + 1 = m.card := by rw [← Multiset.card_cons, Multiset.cons_erase hu]
    omega
  have hBs_len : Bs.length = m.card := by rw [← Multiset.coe_card, hBs_perm]
  set L := Bs.dropLast
  set w := Bs[Bs.length - 1]'(by omega)
  have hBs_eq : Bs = L ++ [w] := by
    have := List.dropLast_append_getLast (show Bs ≠ [] by intro h; rw [h] at hBs_len; simp at hBs_len; omega)
    simpa [L, w, List.getLast_eq_getElem] using this.symm
  have hL_sort : L.Pairwise (· ≤ ·) := (List.pairwise_append.mp (hBs_eq ▸ hBs_sort)).1
  have hm_split : m = w ::ₘ (L : Multiset ℕ) := by
    rw [← hBs_perm, hBs_eq]
    exact Multiset.coe_eq_coe.mpr List.perm_append_comm
  have hL_le : ∀ x ∈ L, x ≤ w := fun x hx =>
    (List.pairwise_append.mp (hBs_eq ▸ hBs_sort)).2.2 x hx w (by simp)
  have hL_2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    hm2 x (by rw [hm_split]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx))
  have hnot : ∃ x ∈ L, x < w := by
    rcases hnc with ⟨u, hu, u2, hu2, hlt⟩
    have hu2_le : u2 ≤ w := by
      rw [hm_split] at hu2
      rcases Multiset.mem_cons.mp hu2 with h1 | h'
      · exact le_of_eq h1
      · exact hL_le u2 (Multiset.mem_coe.mp h')
    rw [hm_split] at hu
    rcases Multiset.mem_cons.mp hu with h1 | h'
    · omega
    · exact ⟨u, Multiset.mem_coe.mp h', by omega⟩
  have hsp : (∃ u ∈ m, ∃ v ∈ m, u + 2 ≤ v) → ∃ x ∈ L, x + 2 ≤ w := by
    rintro ⟨u, hu, u2, hu2, h2⟩
    have hu2_le : u2 ≤ w := by
      rw [hm_split] at hu2
      rcases Multiset.mem_cons.mp hu2 with h1 | h'
      · exact le_of_eq h1
      · exact hL_le u2 (Multiset.mem_coe.mp h')
    rw [hm_split] at hu
    rcases Multiset.mem_cons.mp hu with h1 | h'
    · omega
    · exact ⟨u, Multiset.mem_coe.mp h', by omega⟩
  exact ⟨L, w, hL_sort, hm_split, hL_2, hL_le, hnot, hsp⟩

/-- Master Piece C1 (`HasSafe11Pair`) solver: given `x0 ∈ b, y0 ∈ c` forming a 1-leaf `opWB(x0, x0)`
    or `opWW(x0, x0 + 2)` / `opWW(y0, y0 + 2)` with `t < s` and non-constant remainders having
    `max(spread) ≥ 2`, solves the triple directly via `h2_c1_gc_solve`. -/
private lemma h2_c1_solve_opWB_eq {d p q s x0 : ℕ} {b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hcard : b.card + c.card = p + q - 2)
    (hx0_3 : 3 ≤ x0) (hx0_s : x0 - 3 < s) (hxb : x0 ∈ b) (hxc : x0 ∈ c)
    (hb'_nc : ∃ u ∈ b.erase x0, ∃ v ∈ b.erase x0, u < v)
    (hc'_nc : ∃ u ∈ c.erase x0, ∃ v ∈ c.erase x0, u < v)
    (hsp2 : (∃ u ∈ b.erase x0, ∃ v ∈ b.erase x0, u + 2 ≤ v) ∨
      (∃ u ∈ c.erase x0, ∃ v ∈ c.erase x0, u + 2 ≤ v)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_eq : b = x0 ::ₘ b.erase x0 := (Multiset.cons_erase hxb).symm
  have hc_eq : c = x0 ::ₘ c.erase x0 := (Multiset.cons_erase hxc).symm
  have hb'_2 : ∀ x ∈ b.erase x0, 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_mem_erase hx)
  have hc'_2 : ∀ y ∈ c.erase x0, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_mem_erase hy)
  rcases h2_sorted_max_decomp hb'_2 hb'_nc with ⟨Lb, w, hLb_sort, hb'_split, hLb_2, hLb_le, hnot_b, hsp_b⟩
  rcases h2_sorted_max_decomp hc'_2 hc'_nc with ⟨Lc, v, hLc_sort, hc'_split, hLc_2, hLc_le, hnot_c, hsp_c⟩
  have hsp2' : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v) :=
    hsp2.imp hsp_b hsp_c
  have hsum_b : Lb.sum + w + x0 = d := by
    have h1 := congrArg Multiset.sum (hb_eq.trans (by rw [hb'_split]))
    simp only [Multiset.sum_cons, Multiset.sum_coe] at h1
    clear * - h1 hbsum; omega
  have hsum_c : Lc.sum + v + x0 = d := by
    have h1 := congrArg Multiset.sum (hc_eq.trans (by rw [hc'_split]))
    simp only [Multiset.sum_cons, Multiset.sum_coe] at h1
    clear * - h1 hcsum; omega
  have hlen_sum : Lb.length + Lc.length = p + q - 6 := by
    have h1 := congrArg Multiset.card (hb_eq.trans (by rw [hb'_split]))
    have h2 := congrArg Multiset.card (hc_eq.trans (by rw [hc'_split]))
    simp only [Multiset.card_cons, Multiset.coe_card] at h1 h2
    clear * - h1 h2 hcard hq4 hqp; omega
  rcases h2_c1_gc_solve (Lb := Lb) (Lc := Lc) (f1 := p) (f2 := q) (s_rem := s - (x0 - 3))
      (w := w) (v := v) (sb := 0) (sc := 1)
      (by clear * - hq4 hqp; omega) hq4 (by clear * - hx0_s; omega)
      hLb_sort hLc_sort hLb_2 hLc_2 hLb_le hLc_le hnot_b hnot_c hsp2'
      hlen_sum (by clear * - hsum_b hsum_c; omega)
      (by clear * - hsum_b hpqs hx0_3 hx0_s hq4; omega) rfl with
    ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hspb, hspc, hcd, hwb, hvc, hww, hvv,
      hw1, hw2, hv1, hv2, hwv1, hwv2⟩
  have hb_s_eq : b1.sum + b2.sum = Lb.sum := by
    have h1 := congrArg Multiset.sum hspb; simp only [Multiset.sum_coe, Multiset.sum_add] at h1
    clear * - h1; omega
  have hc_s_eq : c1.sum + c2.sum = Lc.sum := by
    have h1 := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at h1
    clear * - h1; omega
  have hb_c_eq : b1.card + b2.card = Lb.length := by
    have h1 := congrArg Multiset.card hspb; simp only [Multiset.coe_card, Multiset.card_add] at h1
    clear * - h1; omega
  have hc_c_eq : c1.card + c2.card = Lc.length := by
    have h1 := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at h1
    clear * - h1; omega
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx => by
    have := hLb_2 x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have hb2p : ∀ x ∈ b2, 0 < x := fun x hx => by
    have := hLb_2 x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => by
    have := hLc_2 y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy))); omega
  have hc2p : ∀ y ∈ c2, 0 < y := fun y hy => by
    have := hLc_2 y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  have ht2 : HasR1Edge d2 (q - 1) (w2 ::ₘ b2) (v2 ::ₘ (x0 - x0 + 1) ::ₘ c2) w2 v2 := by
    rw [Nat.sub_self, zero_add]
    have h1 := h2_hasR1Edge_h0_of_one (d := d2) (w := w2) (v := v2)
      (br := b2) (cr := 1 ::ₘ c2)
      (by simp only [Multiset.card_cons]; clear * - hcd hq4; omega)
      hw2 hv2 hwv2 hb2p
      (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hc2p y hy')
      (by clear * - hwb; omega)
      (by simp only [Multiset.sum_cons]; clear * - hvc; omega)
      (by simp only [Multiset.card_cons]; clear * - hcd hd1 hq4; omega)
      (Or.inr (Multiset.mem_cons_self 1 c2))
    rwa [show b2.card + (1 ::ₘ c2).card + 1 = q - 1 by simp only [Multiset.card_cons]; clear * - hcd hq4; omega] at h1
  have hgl := h2_opWB_glue (d := d) (f1 := p) (f2 := q) (s := s) (x0 := x0) (y0 := x0)
    (w := w) (v := v) (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by clear * - hq4 hqp; omega) hq4 _hs1 hpqs hx0_3 le_rfl (by clear * - hx0_s; omega) hd1 hd2
    hw1 hw2 hv1 hv2 hww hvv hwv1 hb1p hc1p
    (by clear * - hwb hww hb_s_eq hsum_b; omega)
    (by clear * - hvc hvv hc_s_eq hsum_c; omega)
    (by clear * - hb_c_eq hc_c_eq hcd hlen_sum hq4 hqp; omega)
    ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb_eq, hb'_split, hspb]; exact Multiset.cons_swap w x0 (b1 + b2)
  · rw [hc_eq, hc'_split, hspc]; exact Multiset.cons_swap v x0 (c1 + c2)

/-- Shifted `11`-pair GC solver for `opWW(y0, y0 + 2)` where both `T1` and `T2` have `(sb, sc) = (1, 0)`. -/
private lemma h2_c1_gc_solve_ww {Lb Lc : List ℕ} {f1 f2 s_rem w v : ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s_rem)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v))
    (hcard : Lb.length + Lc.length = f1 + f2 - 6)
    (hsum_eq : Lb.sum + w + 2 = Lc.sum + v)
    (hd_eq : Lc.sum + v = f1 + f2 + s_rem - 2) :
    ∃ (d2 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      f2 - 1 ≤ d2 ∧ d2 ≤ f2 - 1 + s_rem ∧
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = f2 - 3 ∧
      w2 + 1 + b2.sum = d2 ∧ v2 + c2.sum = d2 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  have hw3 : 3 ≤ w := by rcases hnot_all_b with ⟨x, hx, hlt⟩; have := hb2 x hx; omega
  have hv3 : 3 ≤ v := by rcases hnot_all_c with ⟨y, hy, hlt⟩; have := hc2 y hy; omega
  have hwv7 : 7 ≤ w + v := by
    rcases hsp2 with ⟨x, hx, h2⟩ | ⟨y, hy, h2⟩
    · have := hb2 x hx; omega
    · have := hc2 y hy; omega
  have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => le_trans (by decide : 1 ≤ 2) (hb2 x hx)
  have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide : 1 ≤ 2) (hc2 y hy)
  have hgb : maxGapOk (w - 2) Lb := fun i hi => by
    have := hb2 (Lb[i]'(by omega)) (List.getElem_mem (by omega))
    have := hble (Lb[i + 1]'hi) (List.getElem_mem hi); omega
  have hgc : maxGapOk (v - 2) Lc := fun i hi => by
    have := hc2 (Lc[i]'(by omega)) (List.getElem_mem (by omega))
    have := hcle (Lc[i + 1]'hi) (List.getElem_mem hi); omega
  have hhi_b : f2 - 1 + s_rem ≤ Lb.sum + (w - 1) + 1 := by
    clear * - hsum_eq hd_eq hf1 hf2 hs1 hw3; omega
  have hhi_c : f2 - 1 + s_rem ≤ Lc.sum + (v - 1) + 0 := by
    clear * - hd_eq hf1 hf2 hs1 hv3; omega
  have hb_lo := h2_c1_bound hb2 hc2 hw3 hv3 hwv7 hf2 (s1 := 1) (s2 := 0) rfl
    (by clear * - hhi_b hf2 hs1; omega) (by clear * - hhi_c hf2 hs1; omega)
  have hb_hi := h2_c1_bound hb2 hc2 hw3 hv3 hwv7 hf1 (s1 := 1) (s2 := 0) rfl
    (by clear * - hsum_eq hd_eq hf1 hf2 hs1 hw3; omega)
    (by clear * - hd_eq hf1 hf2 hs1 hv3; omega)
  have hmax_b : gcMaxK Lb w (f2 - 1 + s_rem - 1) = Lb.length - gcMinK Lb w (f1 - 1 - 1) := by
    unfold gcMaxK; congr 2; clear * - hsum_eq hd_eq hf1 hf2 hs1; omega
  have hmax_c : gcMaxK Lc v (f2 - 1 + s_rem - 0) = Lc.length - gcMinK Lc v (f1 - 1 - 0) := by
    unfold gcMaxK; congr 2; clear * - hd_eq hf1 hf2 hs1; omega
  have hsp_b_hi1 := (gcMinK_spec (L := Lb) (w := w) (t := f1 - 1 - 1)
    (by clear * - hsum_eq hd_eq hf1 hf2 hs1 hw3; omega)).1
  have hsp_c_hi1 := (gcMinK_spec (L := Lc) (w := v) (t := f1 - 1 - 0)
    (by clear * - hd_eq hf1 hf2 hs1 hv3; omega)).1
  have hright_ok : gcMaxK Lb w (f2 - 1 + s_rem - 1) + gcMaxK Lc v (f2 - 1 + s_rem - 0) = f2 - 3 →
      minSum Lb (gcMaxK Lb w (f2 - 1 + s_rem - 1)) + 1 < f2 - 1 + s_rem - 1 ∨
      minSum Lc (gcMaxK Lc v (f2 - 1 + s_rem - 0)) + 1 < f2 - 1 + s_rem - 0 ∨
      (f2 - 1 < f2 - 1 + s_rem ∧ f2 - 3 ≤ gcMaxK Lb w (f2 - 1 + s_rem - 1 - 1) + gcMaxK Lc v (f2 - 1 + s_rem - 1 - 0)) := by
    intro heq
    rw [hmax_b, hmax_c] at heq ⊢
    have h1 := hb_hi.2 (by clear * - heq hcard hsp_b_hi1 hsp_c_hi1 hf1 hf2; omega)
    have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - gcMinK Lb w (f1 - 1 - 1)) (by clear * - hsp_b_hi1; omega)
    have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - gcMinK Lc v (f1 - 1 - 0)) (by clear * - hsp_c_hi1; omega)
    rw [show Lb.length - (Lb.length - gcMinK Lb w (f1 - 1 - 1)) = gcMinK Lb w (f1 - 1 - 1) by clear * - hsp_b_hi1; omega] at hcb
    rw [show Lc.length - (Lc.length - gcMinK Lc v (f1 - 1 - 0)) = gcMinK Lc v (f1 - 1 - 0) by clear * - hsp_c_hi1; omega] at hcc
    have hsb_sum : (f1 - 1 - 1) + (f2 - 1 + s_rem - 1) = Lb.sum + w := by
      clear * - hsum_eq hd_eq hf1 hf2 hs1; omega
    have hsc_sum : (f1 - 1 - 0) + (f2 - 1 + s_rem - 0) = Lc.sum + v := by
      clear * - hd_eq hf1 hf2 hs1; omega
    rcases h1 with h1b | h1c
    · left; clear * - h1b hcb hsb_sum hw3; omega
    · right; left; clear * - h1c hcc hsc_sum hv3; omega
  have hhi_tot : f2 - 3 ≤ gcMaxK Lb w (f2 - 1 + s_rem - 1) + gcMaxK Lc v (f2 - 1 + s_rem - 0) := by
    rw [hmax_b, hmax_c]; have h1 := hb_hi.1; clear * - h1 hcard hsp_b_hi1 hsp_c_hi1 hf1 hf2; omega
  rcases h2_gc_shift hsb hsc hbp hcp hble hcle (Or.inr hnot_all_b) (Or.inr hnot_all_c) hgb hgc
      hw3 hv3 hwv7 (by clear * - hs1; omega) (by clear * - hf2; omega) (by clear * - hf2; omega)
      hhi_b hhi_c
      (fun d2 hd_lo hd_lt => h2_c1_step hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c hsp2 hw3 hv3 hf2 (sb := 1) (sc := 0) rfl hhi_b hhi_c hd_lo hd_lt)
      hb_lo.1 hhi_tot (fun heq => (hb_lo.2 heq).imp id Or.inl) hright_ok with
    ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp1, hsp2', hcd, hwb, hvc, hww, hvv,
      hw11, hw21, hv11, hv21, hwv1, hwv2⟩
  exact ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hsp1, hsp2', hcd,
    by clear * - hwb hd1 hf2; omega, by clear * - hvc; omega,
    hww, hvv, hw11, hw21, hv11, hv21, hwv1, hwv2⟩

/-- Mirror Piece C1 solver for `opWW(y0, y0 + 2)` (`y0 + 2 ∈ b`, `y0 ∈ c`, `2 ≤ y0`, `y0 - 2 < s`). -/
private lemma h2_c1_solve_opWW_diff2 {d p q s y0 : ℕ} {b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hcard : b.card + c.card = p + q - 2)
    (hy0_2 : 2 ≤ y0) (hy0_s : y0 - 2 < s) (hxb : (y0 + 2) ∈ b) (hyc : y0 ∈ c)
    (hb'_nc : ∃ u ∈ b.erase (y0 + 2), ∃ v ∈ b.erase (y0 + 2), u < v)
    (hc'_nc : ∃ u ∈ c.erase y0, ∃ v ∈ c.erase y0, u < v)
    (hsp2 : (∃ u ∈ b.erase (y0 + 2), ∃ v ∈ b.erase (y0 + 2), u + 2 ≤ v) ∨
      (∃ u ∈ c.erase y0, ∃ v ∈ c.erase y0, u + 2 ≤ v)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_eq : b = (y0 + 2) ::ₘ b.erase (y0 + 2) := (Multiset.cons_erase hxb).symm
  have hc_eq : c = y0 ::ₘ c.erase y0 := (Multiset.cons_erase hyc).symm
  have hb'_2 : ∀ x ∈ b.erase (y0 + 2), 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_mem_erase hx)
  have hc'_2 : ∀ y ∈ c.erase y0, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_mem_erase hy)
  rcases h2_sorted_max_decomp hb'_2 hb'_nc with ⟨Lb, w, hLb_sort, hb'_split, hLb_2, hLb_le, hnot_b, hsp_b⟩
  rcases h2_sorted_max_decomp hc'_2 hc'_nc with ⟨Lc, v, hLc_sort, hc'_split, hLc_2, hLc_le, hnot_c, hsp_c⟩
  have hsp2' : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v) :=
    hsp2.imp hsp_b hsp_c
  have hsum_b : Lb.sum + w + (y0 + 2) = d := by
    have h1 := congrArg Multiset.sum (hb_eq.trans (by rw [hb'_split]))
    simp only [Multiset.sum_cons, Multiset.sum_coe] at h1
    clear * - h1 hbsum; omega
  have hsum_c : Lc.sum + v + y0 = d := by
    have h1 := congrArg Multiset.sum (hc_eq.trans (by rw [hc'_split]))
    simp only [Multiset.sum_cons, Multiset.sum_coe] at h1
    clear * - h1 hcsum; omega
  have hlen_sum : Lb.length + Lc.length = p + q - 6 := by
    have h1 := congrArg Multiset.card (hb_eq.trans (by rw [hb'_split]))
    have h2 := congrArg Multiset.card (hc_eq.trans (by rw [hc'_split]))
    simp only [Multiset.card_cons, Multiset.coe_card] at h1 h2
    clear * - h1 h2 hcard hq4 hqp; omega
  rcases h2_c1_gc_solve_ww (Lb := Lb) (Lc := Lc) (f1 := p) (f2 := q) (s_rem := s - (y0 - 2))
      (w := w) (v := v)
      (by clear * - hq4 hqp; omega) hq4 (by clear * - hy0_s; omega)
      hLb_sort hLc_sort hLb_2 hLc_2 hLb_le hLc_le hnot_b hnot_c hsp2'
      hlen_sum (by clear * - hsum_b hsum_c; omega)
      (by clear * - hsum_c hpqs hy0_2 hy0_s hq4; omega) with
    ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hspb, hspc, hcd, hwb, hvc, hww, hvv,
      hw1, hw2, hv1, hv2, hwv1, hwv2⟩
  have hb_s_eq : b1.sum + b2.sum = Lb.sum := by
    have h1 := congrArg Multiset.sum hspb; simp only [Multiset.sum_coe, Multiset.sum_add] at h1
    clear * - h1; omega
  have hc_s_eq : c1.sum + c2.sum = Lc.sum := by
    have h1 := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at h1
    clear * - h1; omega
  have hb_c_eq : b1.card + b2.card = Lb.length := by
    have h1 := congrArg Multiset.card hspb; simp only [Multiset.coe_card, Multiset.card_add] at h1
    clear * - h1; omega
  have hc_c_eq : c1.card + c2.card = Lc.length := by
    have h1 := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at h1
    clear * - h1; omega
  have hb1p : ∀ x ∈ b1, 1 ≤ x := fun x hx => by
    have := hLb_2 x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have hb2p : ∀ x ∈ b2, 0 < x := fun x hx => by
    have := hLb_2 x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have hc1p : ∀ y ∈ c1, 1 ≤ y := fun y hy => by
    have := hLc_2 y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hy))); omega
  have hc2p : ∀ y ∈ c2, 0 < y := fun y hy => by
    have := hLc_2 y (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  have ht2 : HasR1Edge d2 (q - 1) (w2 ::ₘ ((y0 + 2) - y0 - 1) ::ₘ b2) (v2 ::ₘ c2) w2 v2 := by
    rw [show y0 + 2 - y0 - 1 = 1 by omega]
    have h1 := h2_hasR1Edge_h0_of_one (d := d2) (w := w2) (v := v2)
      (br := 1 ::ₘ b2) (cr := c2)
      (by simp only [Multiset.card_cons]; clear * - hcd hq4; omega)
      hw2 hv2 hwv2
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hb2p x hx')
      hc2p
      (by simp only [Multiset.sum_cons]; clear * - hwb; omega)
      (by clear * - hvc; omega)
      (by simp only [Multiset.card_cons]; clear * - hcd hd1 hq4; omega)
      (Or.inl (Multiset.mem_cons_self 1 b2))
    rwa [show (1 ::ₘ b2).card + c2.card + 1 = q - 1 by simp only [Multiset.card_cons]; clear * - hcd hq4; omega] at h1
  have hgl := h2_opWW_glue (d := d) (f1 := p) (f2 := q) (s := s) (x0 := y0) (y0 := y0 + 2)
    (w := w) (v := v) (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
    (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
    (by clear * - hq4 hqp; omega) hq4 _hs1 hpqs hy0_2 le_rfl (by clear * - hy0_s; omega) hd1 hd2
    hw1 hw2 hv1 hv2 hww hvv hwv1 hb1p hc1p
    (by clear * - hwb hww hb_s_eq hsum_b; omega)
    (by clear * - hvc hvv hc_s_eq hsum_c; omega)
    (by clear * - hb_c_eq hc_c_eq hcd hlen_sum hq4 hqp; omega)
    ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · rw [hb_eq, hb'_split, hspb]; exact Multiset.cons_swap w (y0 + 2) (b1 + b2)
  · rw [hc_eq, hc'_split, hspc]; exact Multiset.cons_swap v y0 (c1 + c2)

/-- Universal `opWB(wp, vp)` crossing at `f2 = p` for ALL of Piece C2 (independent of `M ∣ all`!):
    proves `ok_u(klo)`, `ok_l(khi)`, and ZERO crossing gap (`lo ≤ hi` at maximal `k`). -/
private lemma h2_c2_opWB_crossing {d p q s wp vp w v : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_b : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ wp) (hLc_b : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v)
    (hwp_lt_vp : wp < vp) (hwv_s : wp + vp ≤ s + 6)
    (hLb_nc : ∃ x ∈ Lb ++ [wp], x < w) (hLc_nc : ∃ y ∈ Lc ++ [vp], y < v)
    (hsp2 : (∃ x ∈ Lb ++ [wp], x + 2 ≤ w) ∨ (∃ y ∈ Lc ++ [vp], y + 2 ≤ v))
    (hsum_b : Lb.sum + wp + w = d) (hsum_c : Lc.sum + vp + v = d)
    (hlen : Lb.length + Lc.length = p + q - 6) :
    let ex := vp - wp + 1
    let d2_lo := max (p - 1) (ex + 1)
    let d2_hi := p - 1 + (s - (wp - 3))
    let target := p - 3
    ∃ k, max 0 (target - Lc.length) ≤ k ∧ k ≤ min Lb.length target ∧
      max d2_lo (max (minSum Lb k + 1) (ex + minSum Lc (target - k) + 1)) ≤
      min d2_hi (min (maxSum Lb k + w - 1) (ex + maxSum Lc (target - k) + v - 1)) := by
  intro ex d2_lo d2_hi target
  have hex_eq : ex = vp - wp + 1 := rfl
  have htgt_eq : target = p - 3 := rfl
  obtain ⟨klo, hklo_def⟩ : ∃ x, x = max 0 (target - Lc.length) := ⟨_, rfl⟩
  obtain ⟨khi, hkhi_def⟩ : ∃ x, x = min Lb.length target := ⟨_, rfl⟩
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max (p - 1) (ex + 1) := ⟨_, rfl⟩
  obtain ⟨Dhi, hDhi_def⟩ : ∃ x, x = p - 1 + (s - (wp - 3)) := ⟨_, rfl⟩
  have hDlo_b : p - 1 ≤ Dlo ∧ ex + 1 ≤ Dlo ∧ (Dlo = p - 1 ∨ Dlo = ex + 1) := by
    rw [hDlo_def]; exact ⟨le_max_left _ _, le_max_right _ _, by omega⟩
  have hDhi_eq : Dhi = p - 1 + (s - (wp - 3)) := hDhi_def
  have hD_le : Dlo ≤ Dhi := by clear * - hDlo_b hDhi_eq hex_eq hwp3 hwp_lt_vp hwv_s hq4 hqp; omega
  have hklo_hi : klo ≤ khi := by clear * - hklo_def hkhi_def htgt_eq hlen hq4 hqp; omega
  have hklo_b : target - Lc.length ≤ klo := by rw [hklo_def]; exact le_max_right _ _
  have hkhi_b : khi ≤ Lb.length ∧ khi ≤ target := by rw [hkhi_def]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hok_u_lo : max Dlo (minSum Lb klo + 1) ≤ min Dhi (ex + maxSum Lc (target - klo) + v - 1) := by
    by_cases hkc_lt : target ≤ Lc.length
    · have hk0 : klo = 0 := by clear * - hklo_def hkc_lt; omega
      rw [hk0, Nat.sub_zero]; simp only [minSum, List.take_zero, List.sum_nil, zero_add]
      have hge := maxSum_ge_two_mul (fun y hy => (hLc_b y hy).1) (k := target) hkc_lt
      exact max_le (le_min hD_le (by clear * - hDlo_b hge hex_eq htgt_eq hvp_v hwp3 hwp_lt_vp hq4 hqp; omega))
        (le_min (by clear * - hD_le hDlo_b hq4 hqp; omega) (by clear * - hex_eq hvp_v hwp3 hwp_lt_vp; omega))
    · have hk_pos : klo = target - Lc.length := by clear * - hklo_def hkc_lt; omega
      have hkc_eq : target - klo = Lc.length := by clear * - hk_pos hkc_lt; omega
      have hrem_b : Lb.length - klo = q - 3 := by clear * - hk_pos hkc_lt htgt_eq hlen hq4 hqp; omega
      rw [hkc_eq, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
      have hcmpl := minSum_add_maxSum_compl Lb (k := klo) (le_trans hklo_hi hkhi_b.1)
      have hmx := maxSum_ge_two_mul (fun x hx => (hLb_b x hx).1) (k := Lb.length - klo) (by omega)
      exact max_le
        (le_min hD_le (by clear * - hDlo_b hex_eq hsum_c hvp_v hwp3 hwp_lt_vp hpqs hq4 hqp hwv_s; omega))
        (le_min (by clear * - hrem_b hcmpl hmx hsum_b hwp_w hDhi_eq hpqs hq4 hqp hwp3 hwv_s; omega)
          (by clear * - hrem_b hex_eq hcmpl hmx hsum_b hsum_c hwp_w hvp_v hwp3 hwp_lt_vp hq4 hqp; omega))
  have hok_l_hi : max Dlo (ex + minSum Lc (target - khi) + 1) ≤ min Dhi (maxSum Lb khi + w - 1) := by
    by_cases hkb_lt : target ≤ Lb.length
    · have hk_tgt : khi = target := by clear * - hkhi_def hkb_lt; omega
      rw [hk_tgt, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
      have hmx2 := maxSum_ge_two_mul (fun x hx => (hLb_b x hx).1) (k := target) hkb_lt
      have hcmpl := minSum_add_maxSum_compl Lb (k := Lb.length - target) (by omega)
      rw [show Lb.length - (Lb.length - target) = target by clear * - hkb_lt; omega] at hcmpl
      have hmn_le1 : minSum Lb (Lb.length - target) ≤ minSum Lb target :=
        minSum_mono Lb (by clear * - htgt_eq hlen hq4 hqp; omega)
      have hmn_le2 : minSum Lb target ≤ maxSum Lb target := minSum_le_maxSum hLb_sort hkb_lt
      have h2 : Dlo ≤ maxSum Lb target + w - 1 := by
        clear * - hDlo_b hex_eq htgt_eq hmx2 hcmpl hmn_le1 hmn_le2 hsum_b hsum_c hwp3 hwp_w hvp_v hwp_lt_vp hq4 hqp; omega
      exact max_le (le_min hD_le h2) (le_min (by clear * - hD_le hDlo_b; omega) (by clear * - h2 hDlo_b; omega))
    · have hk_len : khi = Lb.length := by clear * - hkhi_def hkb_lt; omega
      have hrem_c : Lc.length - (target - khi) = q - 3 := by clear * - hk_len hkb_lt htgt_eq hlen hq4 hqp; omega
      have hkc_le_c : target - khi ≤ Lc.length := by clear * - hk_len hkb_lt htgt_eq hlen hq4 hqp; omega
      rw [hk_len, show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
      have hcmpl := minSum_add_maxSum_compl Lc (k := target - Lb.length) (by rw [← hk_len]; exact hkc_le_c)
      have hmx := maxSum_ge_two_mul (fun y hy => (hLc_b y hy).1) (k := Lc.length - (target - Lb.length)) (by omega)
      have hLc_s := list_length_mul_le_sum (L := Lc) (a := 2) (fun y hy => (hLc_b y hy).1)
      have hrem_c' : Lc.length - (target - Lb.length) = q - 3 := by rwa [← hk_len]
      exact max_le
        (le_min hD_le (by clear * - hDlo_b hex_eq hLc_s hsum_b hsum_c hwp3 hwp_w hvp_v hwp_lt_vp hwv_s hpqs hq4 hqp; omega))
        (le_min (by clear * - hrem_c' hex_eq hcmpl hmx hsum_c hDhi_eq hpqs hq4 hqp hwp3 hvp_v hwp_lt_vp hwv_s; omega)
          (by clear * - hrem_c' hex_eq hcmpl hmx hsum_b hsum_c hwp3 hwp_w hvp_v hwp_lt_vp hq4 hqp; omega))
  let P : ℕ → Prop := fun k =>
    max Dlo (minSum Lb k + 1) ≤ min Dhi (ex + maxSum Lc (target - k) + v - 1)
  rcases exists_max_below (P := P) hklo_hi hok_u_lo with ⟨k, hkl, hkh, hPk, hmax⟩
  refine ⟨k, hklo_def ▸ hkl, hkhi_def ▸ hkh, ?_⟩
  dsimp only [d2_lo, d2_hi]
  rw [← hDlo_def, ← hDhi_def]
  set kc := target - k
  have hkc_def : kc = target - k := rfl
  have h1 := minSum_le_maxSum hLb_sort (by clear * - hkh hkhi_b; omega : k ≤ Lb.length)
  have h2 := minSum_le_maxSum hLc_sort (by clear * - hkl hklo_b hkc_def; omega : kc ≤ Lc.length)
  by_contra hlt_ov
  have hPk_b : Dlo ≤ Dhi ∧ Dlo ≤ ex + maxSum Lc kc + v - 1 ∧
      minSum Lb k + 1 ≤ Dhi ∧ minSum Lb k + 1 ≤ ex + maxSum Lc kc + v - 1 := by
    dsimp only [P] at hPk
    exact ⟨le_trans (le_max_left _ _) (le_trans hPk (min_le_left _ _)),
      le_trans (le_max_left _ _) (le_trans hPk (min_le_right _ _)),
      le_trans (le_max_right _ _) (le_trans hPk (min_le_left _ _)),
      le_trans (le_max_right _ _) (le_trans hPk (min_le_right _ _))⟩
  have hfail_l : min Dhi (maxSum Lb k + w - 1) < max Dlo (ex + minSum Lc kc + 1) := by
    by_contra hge; have hle' := not_lt.mp hge
    have ha1 : Dlo ≤ maxSum Lb k + w - 1 := le_trans (le_max_left _ _) (le_trans hle' (min_le_right _ _))
    have ha2 : ex + minSum Lc kc + 1 ≤ Dhi := le_trans (le_max_right _ _) (le_trans hle' (min_le_left _ _))
    have ha3 : ex + minSum Lc kc + 1 ≤ maxSum Lb k + w - 1 := le_trans (le_max_right _ _) (le_trans hle' (min_le_right _ _))
    have hb1 : minSum Lb k + 1 ≤ maxSum Lb k + w - 1 := by clear * - h1 hwp3 hwp_w; omega
    have hb2 : ex + minSum Lc kc + 1 ≤ ex + maxSum Lc kc + v - 1 := by clear * - h2 hvp_v hwp3 hwp_lt_vp; omega
    exact hlt_ov (max_le (le_min hPk_b.1 (le_min ha1 hPk_b.2.1))
      (max_le (le_min hPk_b.2.2.1 (le_min hb1 hPk_b.2.2.2)) (le_min ha2 (le_min ha3 hb2))))
  have hk_lt : k < khi := by
    by_contra hge; have hkeq : k = khi := by clear * - hge hkh; omega
    have hkc_hi : kc = target - khi := by rw [hkc_def, hkeq]
    rw [hkeq, hkc_hi] at hfail_l; exact absurd hok_l_hi (not_le_of_gt hfail_l)
  have hfail_u := lt_of_not_ge (hmax hk_lt)
  rw [show target - (k + 1) = kc - 1 by clear * - hk_lt hkhi_b hkc_def; omega] at hfail_u
  have hLb_ne : 0 < Lb.length := by clear * - hk_lt hkhi_b; omega
  have hLc_ne : 0 < Lc.length := by clear * - hk_lt hklo_b hkhi_b hkl; omega
  have hgc_b : minSum Lb (k + 1) ≤ maxSum Lb k + Lb[0]'hLb_ne :=
    head_golden_crossing hLb_sort (k := k) (by clear * - hk_lt hkhi_b; omega)
  have hgc_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + Lc[0]'hLc_ne := by
    have := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hk_lt hklo_b hkhi_b hkl hkc_def; omega)
    rwa [show kc - 1 + 1 = kc by clear * - hk_lt hkhi_b hkc_def; omega] at this
  have hLb0_le : Lb[0]'hLb_ne ≤ w - 1 := by
    rcases hLb_nc with ⟨x, hx, hxw⟩
    have hle : Lb[0]'hLb_ne ≤ x := by
      rcases List.mem_append.mp hx with hx' | hx'
      · rcases List.getElem_of_mem hx' with ⟨i, hi, rfl⟩
        exact list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
      · simp at hx'; subst hx'; exact (hLb_b (Lb[0]'hLb_ne) (List.getElem_mem hLb_ne)).2
    clear * - hle hxw hwp3 hwp_w; omega
  have hLc0_le : Lc[0]'hLc_ne ≤ v - 1 := by
    rcases hLc_nc with ⟨y, hy, hyv⟩
    have hle : Lc[0]'hLc_ne ≤ y := by
      rcases List.mem_append.mp hy with hy' | hy'
      · rcases List.getElem_of_mem hy' with ⟨i, hi, rfl⟩
        exact list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
      · simp at hy'; subst hy'; exact (hLc_b (Lc[0]'hLc_ne) (List.getElem_mem hLc_ne)).2
    clear * - hle hyv hvp_v hwp3 hwp_lt_vp; omega
  have hsp_sum : Lb[0]'hLb_ne + Lc[0]'hLc_ne ≤ w + v - 3 := by
    rcases hsp2 with ⟨x, hx, hx2⟩ | ⟨y, hy, hy2⟩
    · have hle : Lb[0]'hLb_ne ≤ x := by
        rcases List.mem_append.mp hx with hx' | hx'
        · rcases List.getElem_of_mem hx' with ⟨i, hi, rfl⟩
          exact list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
        · simp at hx'; subst hx'; exact (hLb_b (Lb[0]'hLb_ne) (List.getElem_mem hLb_ne)).2
      clear * - hle hx2 hLc0_le hwp3 hwp_w hvp_v hwp_lt_vp; omega
    · have hle : Lc[0]'hLc_ne ≤ y := by
        rcases List.mem_append.mp hy with hy' | hy'
        · rcases List.getElem_of_mem hy' with ⟨i, hi, rfl⟩
          exact list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
        · simp at hy'; subst hy'; exact (hLc_b (Lc[0]'hLc_ne) (List.getElem_mem hLc_ne)).2
      clear * - hle hy2 hLb0_le hwp3 hwp_w hvp_v hwp_lt_vp; omega
  have hnot_d2_hi : Dhi < minSum Lb (k + 1) + 1 → Dhi < ex + minSum Lc kc + 1 → False := by
    intro ha hb
    have hcb := minSum_add_maxSum_compl Lb (k := k + 1) (by clear * - hk_lt hkhi_b; omega)
    have hcc := minSum_add_maxSum_compl Lc (k := kc) (by clear * - hkl hklo_b hkc_def; omega)
    have hmb := maxSum_ge_two_mul (fun x hx => (hLb_b x hx).1) (k := Lb.length - (k + 1)) (by omega)
    have hmc := maxSum_ge_two_mul (fun y hy => (hLc_b y hy).1) (k := Lc.length - kc) (by omega)
    have hrem_sum : (Lb.length - (k + 1)) + (Lc.length - kc) = q - 4 := by
      clear * - hk_lt hkhi_b hkl hklo_b hkc_def htgt_eq hlen hq4 hqp; omega
    clear * - ha hb hcb hcc hmb hmc hrem_sum hex_eq hsum_b hsum_c hDhi_eq hpqs hq4 hqp hwp3 hwp_w hvp_v hwp_lt_vp hwv_s; omega
  have hnot_d2_lo : maxSum Lb k + w - 1 < Dlo → ex + maxSum Lc (kc - 1) + v - 1 < Dlo → False := by
    intro ha hb
    have hmb := maxSum_ge_two_mul (fun x hx => (hLb_b x hx).1) (k := k) (by clear * - hkh hkhi_b; omega)
    have hmc := maxSum_ge_two_mul (fun y hy => (hLc_b y hy).1) (k := kc - 1) (by clear * - hk_lt hklo_b hkl hkc_def; omega)
    rcases hDlo_b.2.2 with hDp | hDex
    · clear * - ha hb hmb hmc hDp hk_lt hkhi_b hkc_def htgt_eq hwp3 hwp_w hvp_v hwp_lt_vp hq4 hqp; omega
    · clear * - ha hb hmb hmc hDex hvp_v hwp3 hwp_lt_vp; omega
  by_cases hu1 : Dhi < minSum Lb (k + 1) + 1
  · by_cases hl1 : Dhi < ex + minSum Lc kc + 1
    · exact hnot_d2_hi hu1 hl1
    · by_cases hl2 : maxSum Lb k + w - 1 < Dlo
      · clear * - hl2 hgc_b hLb0_le hD_le hu1 hwp3 hwp_w; omega
      · have hl3 : maxSum Lb k + w - 1 < ex + minSum Lc kc + 1 := by
          clear * - hfail_l hl1 hl2 hD_le; omega
        clear * - hu1 hl1 hl3 hgc_b hLb0_le hwp3 hwp_w; omega
  · have hu2 : ex + maxSum Lc (kc - 1) + v - 1 < max Dlo (minSum Lb (k + 1) + 1) := by
      clear * - hfail_u hu1 hD_le; omega
    by_cases hu3 : ex + maxSum Lc (kc - 1) + v - 1 < Dlo
    · by_cases hl2 : maxSum Lb k + w - 1 < Dlo
      · exact hnot_d2_lo hl2 hu3
      · by_cases hl1 : Dhi < ex + minSum Lc kc + 1
        · clear * - hu3 hl1 hgc_c hLc0_le hD_le hvp_v hwp3 hwp_lt_vp; omega
        · have hl3 : maxSum Lb k + w - 1 < ex + minSum Lc kc + 1 := by
            clear * - hfail_l hl1 hl2 hD_le; omega
          clear * - hu3 hl2 hl3 hgc_c hLc0_le hvp_v hwp3 hwp_lt_vp; omega
    · have hu4 : ex + maxSum Lc (kc - 1) + v - 1 < minSum Lb (k + 1) + 1 := by
        clear * - hu2 hu3; omega
      by_cases hl1 : Dhi < ex + minSum Lc kc + 1
      · clear * - hu1 hu4 hl1 hgc_c hLc0_le hex_eq hvp_v hwp3 hwp_lt_vp; omega
      · by_cases hl2 : maxSum Lb k + w - 1 < Dlo
        · clear * - hu3 hu4 hl2 hgc_b hLb0_le hwp3 hwp_w; omega
        · have hl3 : maxSum Lb k + w - 1 < ex + minSum Lc kc + 1 := by
            clear * - hfail_l hl1 hl2 hD_le; omega
          clear * - hu4 hl3 hgc_b hgc_c hsp_sum hwp3 hwp_w hvp_v hwp_lt_vp; omega

/-- Helper: extract a single element `x ∈ L` from a sorted ascending list `L`, preserving sortedness. -/
private lemma h2_sorted_erase {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ L) :
    ∃ L' : List ℕ, L'.Pairwise (· ≤ ·) ∧ (L : Multiset ℕ) = x ::ₘ (L' : Multiset ℕ) ∧
      L'.length + 1 = L.length ∧ L'.sum + x = L.sum ∧
      (∀ u ∈ L', u ∈ L) := by
  refine ⟨L.erase x, hs.sublist (List.erase_sublist), ?_, ?_, ?_, fun u hu => List.mem_of_mem_erase hu⟩
  · have hp : L.Perm (x :: L.erase x) := List.perm_cons_erase hx
    exact (Multiset.coe_eq_coe.mpr hp).trans (by simp)
  · have := List.length_erase_of_mem hx; have := List.length_pos_of_mem hx; omega
  · have hp : L.Perm (x :: L.erase x) := List.perm_cons_erase hx
    have := hp.sum_eq; simp only [List.sum_cons] at this; omega

/-- Helper: in a sorted ascending list `L`, if `∃ x ∈ L, P x`, there is a smallest element satisfying `P`
    (every earlier/other element satisfying `P` is `≥ y`). -/
private lemma h2_sorted_exists_min_pred {L : List ℕ} {P : ℕ → Prop} (hs : L.Pairwise (· ≤ ·))
    (hex : ∃ x ∈ L, P x) :
    ∃ y ∈ L, P y ∧ ∀ z ∈ L, P z → y ≤ z := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    have hat : ∀ z ∈ t, a ≤ z := (List.pairwise_cons.mp hs).1
    have hts : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
    by_cases ha : P a
    · refine ⟨a, List.mem_cons_self .., ha, fun z hz _ => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'; exact le_rfl; exact hat z hz'
    · have hex' : ∃ x ∈ t, P x := by
        rcases hex with ⟨x, hx, hPx⟩
        rcases List.mem_cons.mp hx with rfl | hx'; exact absurd hPx ha; exact ⟨x, hx', hPx⟩
      rcases ih hts hex' with ⟨y, hy, hPy, hmin⟩
      refine ⟨y, List.mem_cons_of_mem a hy, hPy, fun z hz hPz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'; exact absurd hPz ha; exact hmin z hz' hPz

private lemma h2_c2_my_d2_lo_le {d p q s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x) ∧
        (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)))
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos)) :
    max p (max (bf.sum + 1) (cf.sum + 1)) ≤ p + s := by
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hLb_s2 : 2 * Lb.length ≤ Lb.sum := by
    have := list_length_mul_le_sum (L := Lb) (a := 2) hLb_ge2; omega
  have hLc_s2 : 2 * Lc.length ≤ Lc.sum := by
    have := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; omega
  have hsb_hi : bf.sum + 1 ≤ p + s := by
    rcases hcases with ⟨hbf, hcf, hyw, _⟩ | ⟨hbf, hcf, _⟩ | ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, _, _, _, _⟩
    · have hbf_s : bf.sum = M + y := by simp [hbf]
      have hcf_s : cf.sum = 0 := by simp [hcf]
      by_cases hLc0 : Lc = []
      · rw [hLc0] at hcard; simp at hcard; omega
      · have hvp_in : vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc0) one_pos) :=
          hLb0_vp hLc0 (Or.inl hcf)
        have hLc_s : 2 * (Lc.length - 1) + vp ≤ Lc.sum := by
          have h1 : Lc = Lc.dropLast ++ [Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc0) one_pos)] := by
            simpa [List.getLast_eq_getElem] using (List.dropLast_append_getLast hLc0).symm
          have h2 := list_length_mul_le_sum (L := Lc.dropLast) (a := 2)
            (fun z hz => hLc_ge2 z (List.mem_of_mem_dropLast hz))
          have hlen_d : Lc.dropLast.length = Lc.length - 1 := List.length_dropLast
          have h3 := congrArg List.sum h1
          simp only [List.sum_append, List.sum_singleton] at h3; omega
        have hLc_len1 : 1 ≤ Lc.length := List.length_pos_of_ne_nil hLc0
        have hb1 : 2 * Lb.length + wp ≤ Lb.sum + w := by clear * - hLb_s2 hwp_w; omega
        have hb2 : 2 * (Lc.length - 1) + 3 ≤ Lb.sum + w := by
          clear * - hLc_s hbf_s hcf_s hb_sum hc_sum hyw hM2 hMy hwp_lt_vp hvp_v; omega
        by_cases hq5 : 5 ≤ q
        · clear * - hb1 hb2 hcard hLc_len1 hq5 hqp hpqs hb_sum hwp3; omega
        · have hq_eq : q = 4 := by clear * - hq4 hq5; omega
          by_cases hLb0 : Lb.length = 0
          · clear * - hb2 hcard hLb0 hLc_len1 hq_eq hqp hpqs hb_sum; omega
          · clear * - hb1 hLb0 hq_eq hpqs hb_sum hwp3; omega
    · have hbf_s : bf.sum = M := by simp [hbf]
      have hcf_s : cf.sum = y := by simp [hcf]
      omega
    · have hbf_s : bf.sum = y := by simp [hbf]
      have hcf_s : cf.sum = M := by simp [hcf]
      omega
    · have hbf_s : bf.sum = 0 := by simp [hbf]
      omega
  have hsc_hi : cf.sum + 1 ≤ p + s := by
    rcases hcases with ⟨_, hcf, _, _⟩ | ⟨hbf, hcf, hyv⟩ | ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, hyv, hLb_prop, hlt_w, _⟩
    · have hcf_s : cf.sum = 0 := by simp [hcf]
      omega
    · have hbf_s : bf.sum = M := by simp [hbf]
      have hcf_s : cf.sum = y := by simp [hcf]
      omega
    · have hbf_s : bf.sum = y := by simp [hbf]
      have hcf_s : cf.sum = M := by simp [hcf]
      omega
    · have hbf_s : bf.sum = 0 := by simp [hbf]
      have hcf_s : cf.sum = M + y := by simp [hcf]
      have hLb_ge3 : ∀ x ∈ Lb, M + 1 ≤ x := fun x hx => by
        rcases hLb_prop x hx with h1 | h2 <;> omega
      have h3Lb : 3 * Lb.length ≤ Lb.sum := by
        have := list_length_mul_le_sum (L := Lb) (a := 3) (fun x hx => by have := hLb_ge3 x hx; omega); omega
      have hw4 : 4 ≤ w := by
        rcases hlt_w with ⟨x, hx, hxw⟩; have := hLb_ge3 x hx; omega
      by_cases hLc_pos : 1 ≤ Lc.length
      · omega
      · have hLc0 : Lc.length = 0 := by omega
        have hLc_s0 : Lc.sum = 0 := by rw [List.eq_nil_of_length_eq_zero hLc0]; simp
        by_cases hLb2 : Lb.length = 2
        · have hLb_sM : Lb.length * (M + 1) ≤ Lb.sum := list_length_mul_le_sum hLb_ge3
          have hw_geM : M + 2 ≤ w := by
            rcases hlt_w with ⟨x, hx, hxw⟩; have := hLb_ge3 x hx; omega
          have hv5 : 5 ≤ v := by
            by_contra hv4
            have hv_eq : v = 4 := by omega
            by_cases hM2' : M = 2
            · have hy_eq : y = 3 := by
                by_contra hne
                have hy4 : y = 4 := by omega
                exact hndvd (by rw [hM2', hy4]; decide)
              rw [hLb2] at hLb_sM; omega
            · have hM3 : M = 3 := by omega
              rw [hLb2] at hLb_sM; omega
          omega
        · omega
  exact max_le (by omega) (max_le hsb_hi hsc_hi)

/-- Part 2 of greedy `{M, y}` bounds: `hlo` and `hleft_ok` at `d2_lo = max p (max (bf.sum + 1) (cf.sum + 1))`. -/
private lemma h2_c2_my_hlo {d p q s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp)
    (hM2 : 2 ≤ M) (hMy : M < y)
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hd_le : max p (max (bf.sum + 1) (cf.sum + 1)) ≤ p + s)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x) ∧
        (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)))
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos)) :
    let sb := bf.sum
    let sc := cf.sum
    let d2_lo := max p (max (sb + 1) (sc + 1))
    gcMinK Lb w (d2_lo - sb) + gcMinK Lc v (d2_lo - sc) ≤ p - 3 ∧
    (gcMinK Lb w (d2_lo - sb) + gcMinK Lc v (d2_lo - sc) = p - 3 →
      d2_lo - sb < maxSum Lb (gcMinK Lb w (d2_lo - sb)) + (w - 1) ∨
      d2_lo - sc < maxSum Lc (gcMinK Lc v (d2_lo - sc)) + (v - 1)) := by
  intro sb sc d2_lo
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max p (max (sb + 1) (sc + 1)) := ⟨_, rfl⟩
  dsimp only [d2_lo]
  rw [← hDlo_def]
  rw [← hDlo_def] at hd_le
  have hsb_sc : sb + sc = M + y := by
    rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, _, _⟩ <;>
      simp [sb, sc]
    omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hlo_hi_b : Dlo - sb ≤ Lb.sum + (w - 1) := by clear * - hd_le hb_sum hpqs hq4 hwp3 hwp_w; omega
  have hlo_hi_c : Dlo - sc ≤ Lc.sum + (v - 1) := by clear * - hd_le hc_sum hpqs hq4 hvp_v hwp3 hwp_lt_vp; omega
  set kb_lo := gcMinK Lb w (Dlo - sb)
  set kc_lo := gcMinK Lc v (Dlo - sc)
  have hsp_b_lo := gcMinK_spec (L := Lb) (w := w) (t := Dlo - sb) hlo_hi_b
  have hsp_c_lo := gcMinK_spec (L := Lc) (w := v) (t := Dlo - sc) hlo_hi_c
  have hDlo_b : p ≤ Dlo ∧ sb + 1 ≤ Dlo ∧ sc + 1 ≤ Dlo ∧ (Dlo = p ∨ Dlo = sb + 1 ∨ Dlo = sc + 1) := by
    rw [hDlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), by omega⟩
  by_cases hdp : Dlo = p
  · have hlt : kb_lo + kc_lo < p - 3 := by
      by_cases hb0 : kb_lo = 0
      · by_cases hc0 : kc_lo = 0
        · clear * - hb0 hc0 hq4 hqp; omega
        · have hgc := gcMinK_ge2_bound hLc_ge2 (w := v) (t := Dlo - sc) (by omega) hlo_hi_c (by omega)
          clear * - hb0 hc0 hgc hdp hDlo_b hsb_sc hM2 hMy hvp_v hwp3 hwp_lt_vp hq4 hqp; omega
      · by_cases hc0 : kc_lo = 0
        · have hgb := gcMinK_ge2_bound hLb_ge2 (w := w) (t := Dlo - sb) (by omega) hlo_hi_b (by omega)
          clear * - hb0 hc0 hgb hdp hDlo_b hsb_sc hM2 hMy hwp3 hwp_w hq4 hqp; omega
        · have hgb := gcMinK_ge2_bound hLb_ge2 (w := w) (t := Dlo - sb) (by omega) hlo_hi_b (by omega)
          have hgc := gcMinK_ge2_bound hLc_ge2 (w := v) (t := Dlo - sc) (by omega) hlo_hi_c (by omega)
          clear * - hb0 hc0 hgb hgc hdp hDlo_b hsb_sc hM2 hMy hwp3 hwp_w hvp_v hwp_lt_vp hq4 hqp; omega
    exact ⟨by omega, fun heq => by omega⟩
  · by_cases hdsb : Dlo = sb + 1
    · have hkb0 : kb_lo = 0 := by
        by_contra hpos
        have h1 := hsp_b_lo.2.2 0 (by omega)
        simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add] at h1
        clear * - h1 hdsb hwp3 hwp_w; omega
      have hkc_le_1 : kc_lo ≤ 1 ∧ (kc_lo = p - 3 → Dlo - sc < maxSum Lc kc_lo + (v - 1)) := by
        have hsb_2wp : sb + 1 - sc ≤ 2 * wp := by
          rcases hcases with ⟨hbf, hcf, hyw, _⟩ | ⟨hbf, hcf, _⟩ | ⟨hbf, hcf, hyw⟩ | ⟨hbf, _, _, _, _, _⟩
          · have h1 : sb = M + y := by simp [sb, hbf]
            have h2 : sc = 0 := by simp [sc, hcf]
            clear * - h1 h2 hyw hMy; omega
          · have h1 : sb = M := by simp [sb, hbf]
            have h2 : sc = y := by simp [sc, hcf]
            clear * - h1 h2 hMy hwp3; omega
          · have h1 : sb = y := by simp [sb, hbf]
            have h2 : sc = M := by simp [sc, hcf]
            clear * - h1 h2 hyw hMy hM2; omega
          · have h1 : sb = 0 := by simp [sb, hbf]
            clear * - h1 hdsb hDlo_b hq4 hqp; omega
        by_cases hLc_empty : Lc = []
        · have hkc0 : kc_lo = 0 := by
            have h1 : kc_lo ≤ Lc.length := hsp_c_lo.1
            rw [hLc_empty, List.length_nil] at h1; omega
          exact ⟨by omega, fun h => by clear * - h hkc0 hq4 hqp; omega⟩
        · have hcf_ne : cf = 0 ∨ cf = {M} := by
            rcases hcases with ⟨_, hcf, _, _⟩ | ⟨hbf, hcf, _⟩ | ⟨_, hcf, _⟩ | ⟨hbf, _, _, _, _, _⟩
            · exact Or.inl hcf
            · exfalso; have h1 : sb = M := by simp [sb, hbf]
              have h2 : sc = y := by simp [sc, hcf]
              clear * - h1 h2 hdsb hDlo_b hMy; omega
            · exact Or.inr hcf
            · have h1 : sb = 0 := by simp [sb, hbf]
              clear * - h1 hdsb hDlo_b hq4 hqp; omega
          have hvp_last := hLb0_vp hLc_empty hcf_ne
          have hmx1 : vp ≤ maxSum Lc 1 := by
            have hlt_last : Lc.length - 1 < Lc.length := Nat.sub_lt (List.length_pos_of_ne_nil hLc_empty) one_pos
            have hdrop : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'hlt_last] := by
              have := List.dropLast_append_getLast hLc_empty
              have h1 : Lc.drop (Lc.length - 1) = [Lc.getLast hLc_empty] := by
                conv_lhs => rw [← this]
                rw [List.drop_append_of_le_length (by simp)]
                simp
              simpa [List.getLast_eq_getElem] using h1
            simp only [maxSum, hdrop, List.sum_singleton]; exact hvp_last
          have hkc1 : kc_lo ≤ 1 := by
            by_contra hgt
            have h1 := hsp_c_lo.2.2 1 (by omega)
            clear * - h1 hdsb hsb_2wp hmx1 hwp_lt_vp hvp_v; omega
          refine ⟨hkc1, fun heq => ?_⟩
          have hkc_e1 : kc_lo = 1 := by clear * - heq hkc1 hq4 hqp; omega
          rw [hkc_e1]; clear * - hdsb hsb_2wp hmx1 hwp_lt_vp hvp_v; omega
      exact ⟨by clear * - hkb0 hkc_le_1 hq4 hqp; omega, fun heq => Or.inr (hkc_le_1.2 (by clear * - heq hkb0; omega))⟩
    · have hdsc : Dlo = sc + 1 := by clear * - hDlo_b hdp hdsb; omega
      have hkc0 : kc_lo = 0 := by
        by_contra hpos
        have h1 := hsp_c_lo.2.2 0 (by omega)
        simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add] at h1
        clear * - h1 hdsc hvp_v hwp3 hwp_lt_vp; omega
      have hright_strict : Dlo - sc < maxSum Lc kc_lo + (v - 1) := by
        rw [hkc0]; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add]
        clear * - hdsc hvp_v hwp3 hwp_lt_vp; omega
      have hkb_le : kb_lo ≤ p - 3 := by
        by_cases hLb_small : Lb.length ≤ p - 3
        · exact le_trans hsp_b_lo.1 hLb_small
        · set r := Lb.length - (p - 3)
          have hr1 : 1 ≤ r := by clear * - hLb_small; omega
          have hr_2 : 2 * r ≤ Lb.length := by clear * - hLb_small hcard hq4 hqp; omega
          have hcmpl := minSum_add_maxSum_compl Lb (k := r) (by omega)
          rw [show Lb.length - r = p - 3 by clear * - hLb_small; omega] at hcmpl
          have hmin_bound : minSum Lb r + 2 ≤ Lc.sum + v := by
            rcases hcases with ⟨_, hcf, _, _⟩ | ⟨hbf, hcf, hyv⟩ | ⟨hbf, hcf, _⟩ | ⟨hbf, hcf, hyv, hLb_prop, hlt_w, _⟩
            · have h1 : sc = 0 := by simp [sc, hcf]
              clear * - h1 hdsc hDlo_b hq4 hqp; omega
            · have hsb_e : sb = M := by simp [sb, hbf]
              have hsc_e : sc = y := by simp [sc, hcf]
              have h2mn : 2 * minSum Lb r ≤ Lb.sum := by
                have h1 := minSum_mono Lb (by omega : r ≤ Lb.length - r)
                have h2 := minSum_le_maxSum hsb (by omega : Lb.length - r ≤ Lb.length)
                have h3 := minSum_add_maxSum_compl Lb (k := r) (by omega)
                omega
              clear * - h2mn hsb_e hsc_e hb_sum hc_sum hyv hM2 hwp3 hwp_w hvp_v hwp_lt_vp; omega
            · have hsb_e : sb = y := by simp [sb, hbf]
              have hsc_e : sc = M := by simp [sc, hcf]
              clear * - hsb_e hsc_e hdsc hDlo_b hMy; omega
            · have hb_sum' : Lb.sum + w = d := by rw [hbf] at hb_sum; simpa using hb_sum
              have hc_sum' : M + y + Lc.sum + v = d := by rw [hcf] at hc_sum; simp at hc_sum; omega
              set Bf := Lb ++ [w]
              have hBf_sort : Bf.Pairwise (· ≤ ·) := by
                rw [List.pairwise_append]
                exact ⟨hsb, by simp, fun x hx z hz => by simp at hz; subst hz; exact le_trans (hb_b x hx).2 hwp_w⟩
              have hBf_len : Bf.length = Lb.length + 1 := by simp [Bf]
              have hBf_sum : Bf.sum = d := by simp [Bf]; omega
              have hmn_eq : minSum Bf r = minSum Lb r := by
                simp only [minSum, Bf, List.take_append_of_le_length (by omega : r ≤ Lb.length)]
              have hmul := mul_minSum_le hBf_sort (k := r) (by rw [hBf_len]; omega)
              rw [hBf_len, hBf_sum, hmn_eq] at hmul
              have h2r_mul : (2 * r + 1) * minSum Lb r ≤ r * d :=
                le_trans (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ Lb.length + 1)) hmul
              have hLb_ne : 0 < Lb.length := by omega
              have hLb0_lt_w : Lb[0]'hLb_ne < w := by
                rcases hlt_w with ⟨x, hx, hxw⟩
                rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                have := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
                omega
              rcases hLb_prop (Lb[0]'hLb_ne) (List.getElem_mem hLb_ne) with h2M | hy_le
              · have hLb_ge2M : ∀ x ∈ Lb, 2 * M ≤ x := fun x hx => by
                  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                  exact le_trans h2M (list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi)
                have hLb_s2M : Lb.length * (2 * M) ≤ Lb.sum := list_length_mul_le_sum hLb_ge2M
                have hw_ge : 2 * M + 1 ≤ w := by omega
                have hd_ge : (2 * r + 1) * (2 * M) + 1 ≤ d := by
                  have h1 : (2 * r) * (2 * M) ≤ Lb.length * (2 * M) := Nat.mul_le_mul_right _ hr_2
                  nlinarith only [h1, hLb_s2M, hb_sum', hw_ge]
                have hd_le' : d ≤ M + 2 * (Lc.sum + v) := by omega
                nlinarith only [h2r_mul, hd_ge, hd_le', hM2, hr1]
              · have hLb_gey : ∀ x ∈ Lb, y ≤ x := fun x hx => by
                  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                  exact le_trans hy_le (list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi)
                have hLb_sy : Lb.length * y ≤ Lb.sum := list_length_mul_le_sum hLb_gey
                by_cases hr_eq1 : r = 1
                · have hmn1 : minSum Lb r = Lb[0]'hLb_ne := by
                    rw [hr_eq1]
                    have htake1 : Lb.take 1 = [Lb[0]'hLb_ne] := by
                      cases Lb with
                      | nil => simp at hLb_ne
                      | cons a t => rfl
                    simp [minSum, htake1]
                  have hLb_ge0 : ∀ x ∈ Lb, Lb[0]'hLb_ne ≤ x := fun x hx => by
                    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                    exact list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
                  have hLb_s0 : Lb.length * Lb[0]'hLb_ne ≤ Lb.sum := list_length_mul_le_sum hLb_ge0
                  have hLb_len2 : 2 ≤ Lb.length := by omega
                  have h2_mul : 2 * Lb[0]'hLb_ne ≤ Lb.length * Lb[0]'hLb_ne := Nat.mul_le_mul_right _ hLb_len2
                  rw [hmn1]; omega
                · have hr2 : 2 ≤ r := by omega
                  have hw_ge : y + 1 ≤ w := by omega
                  have hd_ge : (2 * r + 1) * y + 1 ≤ d := by
                    have h1 : (2 * r) * y ≤ Lb.length * y := Nat.mul_le_mul_right _ hr_2
                    nlinarith only [h1, hLb_sy, hb_sum', hw_ge]
                  have hd_le' : d + 1 ≤ 2 * y + (Lc.sum + v) := by omega
                  have hX_ge : 2 * r * y + 2 ≤ y + (Lc.sum + v) := by
                    nlinarith only [hd_ge, hd_le']
                  have hmn_ge : r * y ≤ minSum Lb r := by
                    have := list_length_mul_le_sum (L := Lb.take r) (a := y)
                      (fun x hx => hLb_gey x (List.mem_of_mem_take hx))
                    simp only [minSum, List.length_take, min_eq_left (by omega : r ≤ Lb.length)] at this ⊢
                    exact this
                  have hy3 : 3 ≤ y := by omega
                  nlinarith only [h2r_mul, hd_le', hX_ge, hmn_ge, hr2, hy3]
          by_contra hgt
          have h1 := hsp_b_lo.2.2 (p - 3) (by omega)
          clear * - h1 hcmpl hmin_bound hdsc hb_sum hc_sum hwp3 hwp_w; omega
      exact ⟨by clear * - hkb_le hkc0; omega, fun _ => Or.inr hright_strict⟩

/-- Part 3 of greedy `{M, y}` bounds: `hhi` and `hright_ok` at `d2_hi = p + s` when `9 ≤ w + v`. -/
private lemma h2_c2_my_hhi {d p q s M wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + s = d)
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp)
    (hM2 : 2 ≤ M) (hwv9 : 9 ≤ w + v)
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hsb_hi : bf.sum + 1 ≤ p + s) (hsc_hi : cf.sum + 1 ≤ p + s) :
    p - 3 ≤ gcMaxK Lb w (p + s - bf.sum) + gcMaxK Lc v (p + s - cf.sum) ∧
    (gcMaxK Lb w (p + s - bf.sum) + gcMaxK Lc v (p + s - cf.sum) = p - 3 →
      minSum Lb (gcMaxK Lb w (p + s - bf.sum)) + 1 < p + s - bf.sum ∨
      minSum Lc (gcMaxK Lc v (p + s - cf.sum)) + 1 < p + s - cf.sum) := by
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hq_hi_b : q ≤ Lb.sum + (w - 1) := by clear * - hsb_hi hb_sum hpqs hwp3 hwp_w; omega
  have hq_hi_c : q ≤ Lc.sum + (v - 1) := by clear * - hsc_hi hc_sum hpqs hvp_v hwp3 hwp_lt_vp; omega
  obtain ⟨kb1, hkb1_def⟩ : ∃ x, x = gcMinK Lb w q := ⟨_, rfl⟩
  obtain ⟨kc1, hkc1_def⟩ : ∃ x, x = gcMinK Lc v q := ⟨_, rfl⟩
  have hsp_b1 := gcMinK_spec (L := Lb) (w := w) (t := q) hq_hi_b
  have hsp_c1 := gcMinK_spec (L := Lc) (w := v) (t := q) hq_hi_c
  rw [← hkb1_def] at hsp_b1
  rw [← hkc1_def] at hsp_c1
  have hmx_b : 2 * kb1 ≤ maxSum Lb kb1 := maxSum_ge_two_mul hLb_ge2 hsp_b1.1
  have hmx_c : 2 * kc1 ≤ maxSum Lc kc1 := maxSum_ge_two_mul hLc_ge2 hsp_c1.1
  have hmax_b : gcMaxK Lb w (p + s - bf.sum) = Lb.length - kb1 := by
    rw [hkb1_def]; unfold gcMaxK; congr 2; clear * - hb_sum hpqs hsb_hi; omega
  have hmax_c : gcMaxK Lc v (p + s - cf.sum) = Lc.length - kc1 := by
    rw [hkc1_def]; unfold gcMaxK; congr 2; clear * - hc_sum hpqs hsc_hi; omega
  have hq_bd : kb1 + kc1 ≤ q - 3 ∧ (kb1 + kc1 = q - 3 → q < maxSum Lb kb1 + (w - 1) ∨ q < maxSum Lc kc1 + (v - 1)) := by
    by_cases hb0 : kb1 = 0
    · by_cases hc0 : kc1 = 0
      · exact ⟨by clear * - hb0 hc0 hq4; omega, fun h => by clear * - h hb0 hc0 hq4; omega⟩
      · have hgc := gcMinK_ge2_bound hLc_ge2 (w := v) (t := q) (by omega) hq_hi_c (by rw [← hkc1_def]; omega)
        rw [← hkc1_def] at hgc
        exact ⟨by clear * - hb0 hc0 hgc hvp_v hwp3 hwp_lt_vp hq4; omega,
          fun heq => Or.inr (by clear * - heq hb0 hc0 hgc hmx_c hvp_v hwp3 hwp_lt_vp hq4; omega)⟩
    · by_cases hc0 : kc1 = 0
      · have hgb := gcMinK_ge2_bound hLb_ge2 (w := w) (t := q) (by omega) hq_hi_b (by rw [← hkb1_def]; omega)
        rw [← hkb1_def] at hgb
        refine ⟨by clear * - hb0 hc0 hgb hwp3 hwp_w hq4; omega, fun heq => ?_⟩
        by_cases hw3 : w = 3
        · by_cases hq4' : q = 4
          · right; rw [hc0]; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add]
            clear * - hw3 hq4' hwv9; omega
          · left; clear * - heq hb0 hc0 hgb hmx_b hw3 hq4' hq4; omega
        · left; clear * - heq hb0 hc0 hgb hmx_b hw3 hwp3 hwp_w hq4; omega
      · have hgb := gcMinK_ge2_bound hLb_ge2 (w := w) (t := q) (by omega) hq_hi_b (by rw [← hkb1_def]; omega)
        have hgc := gcMinK_ge2_bound hLc_ge2 (w := v) (t := q) (by omega) hq_hi_c (by rw [← hkc1_def]; omega)
        rw [← hkb1_def] at hgb; rw [← hkc1_def] at hgc
        refine ⟨by clear * - hb0 hc0 hgb hgc hwv9 hq4; omega, fun heq => ?_⟩
        by_cases h1 : q < maxSum Lb kb1 + (w - 1)
        · exact Or.inl h1
        · exact Or.inr (by clear * - h1 heq hmx_b hmx_c hwv9 hwp3 hwp_w hvp_v hwp_lt_vp hq4; omega)
  rw [hmax_b, hmax_c]
  refine ⟨by clear * - hq_bd hsp_b1 hsp_c1 hcard hq4 hqp; omega, fun heq => ?_⟩
  have heq1 : kb1 + kc1 = q - 3 := by clear * - heq hsp_b1 hsp_c1 hcard hq4 hqp; omega
  have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - kb1) (by clear * - hsp_b1; omega)
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc1) (by clear * - hsp_c1; omega)
  rw [show Lb.length - (Lb.length - kb1) = kb1 by clear * - hsp_b1; omega] at hcb
  rw [show Lc.length - (Lc.length - kc1) = kc1 by clear * - hsp_c1; omega] at hcc
  rcases hq_bd.2 heq1 with h1 | h2
  · left; clear * - h1 hcb hb_sum hpqs hwp3 hwp_w; omega
  · right; clear * - h2 hcc hc_sum hpqs hvp_v hwp3 hwp_lt_vp; omega

/-- Shared `h2_direct_glue` finish for forced `{M, y}` with `w2 ≠ v2` (`2 * gcd(bf + cf + b2 + c2) ≤ M`). -/
private lemma h2_c2_my_glue {d p q s M y w v d2 w1 w2 v1 v2 : ℕ}
    {Lb Lc : List ℕ} {bf cf b1 b2 c1 c2 : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hM2 : 2 ≤ M) (hndvd : ¬ M ∣ y) (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hLb_M : ∀ x ∈ Lb, M ≤ x) (hLc_M : ∀ z ∈ Lc, M ≤ z)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hspb : (Lb : Multiset ℕ) = b1 + b2) (hspc : (Lc : Multiset ℕ) = c1 + c2)
    (hcd2 : b2.card + c2.card = p - 3)
    (hd1 : p ≤ d2) (hd2 : d2 ≤ p + s)
    (hwb : w2 + bf.sum + b2.sum = d2) (hvc : v2 + cf.sum + c2.sum = d2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hwv1 : 3 ≤ w1 + v1) (hne : w2 ≠ v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb1_M : ∀ x ∈ b1, M ≤ x := fun x hx => hLb_M x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hb2_M : ∀ x ∈ b2, M ≤ x := fun x hx => hLb_M x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hc1_M : ∀ z ∈ c1, M ≤ z := fun z hz => hLc_M z (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hz)))
  have hc2_M : ∀ z ∈ c2, M ≤ z := fun z hz => hLc_M z (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hz)))
  have h2g : 2 * ((bf + b2) + (cf + c2)).gcd ≤ M := by
    apply h2_two_mul_gcd_le_of_nondiv hM2 _ _ hndvd
    · rcases Multiset.mem_add.mp hM_in with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
    · rcases Multiset.mem_add.mp hy_in with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
  have ht2 : HasR1Edge d2 p (w2 ::ₘ (bf + b2)) (v2 ::ₘ (cf + c2)) w2 v2 := by
    have h := h2_hasR1Edge_h0_of_2g_le_M (d := d2) (w := w2) (v := v2) (M := M)
      (br := bf + b2) (cr := cf + c2) hw2 hv2 hne hM2
      (fun x hx => by rcases Multiset.mem_add.mp hx with h1 | h2; exact hbf_M x h1; exact hb2_M x h2)
      (fun z hz => by rcases Multiset.mem_add.mp hz with h1 | h2; exact hcf_M z h1; exact hc2_M z h2)
      (by simp only [Multiset.sum_add]; omega) (by simp only [Multiset.sum_add]; omega) h2g
    rwa [show (bf + b2).card + (cf + c2).card + 1 = p by simp only [Multiset.card_add]; omega] at h
  have hb_s_eq : b1.sum + b2.sum = Lb.sum := by
    have := congrArg Multiset.sum hspb; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hc_s_eq : c1.sum + c2.sum = Lc.sum := by
    have := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hb_c_eq : b1.card + b2.card = Lb.length := by
    have := congrArg Multiset.card hspb; simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hc_c_eq : c1.card + c2.card = Lc.length := by
    have := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hgl := h2_direct_glue (d := d) (f1 := q) (f2 := p) (s := s) (w := w) (v := v)
    (w1 := w1) (w2 := w2) (v1 := v1) (v2 := v2) (d2 := d2)
    (b1 := b1) (b2 := bf + b2) (c1 := c1) (c2 := cf + c2)
    hq4 (by omega) hs1 (by omega) hd1 hd2 hw1 hw2 hv1 hv2 hww hvv hwv1
    (fun x hx => by have := hb1_M x hx; omega)
    (fun z hz => by have := hc1_M z hz; omega)
    (by omega) (by omega)
    (by simp only [Multiset.card_cons]; omega) ht2
  refine h2_real_cast rfl (Multiset.cons_swap q p _) ?_ ?_ hgl
  · rw [hspb]; congr 1; ac_rfl
  · rw [hspc]; congr 1; ac_rfl

/-- Helper: for any ascending sorted list `L`, `(L : Multiset ℕ).sort (· ≤ ·) = L`. -/
private lemma h2_sorted_sort_eq {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) :
    (L : Multiset ℕ).sort (· ≤ ·) = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort (L : Multiset ℕ) (· ≤ ·)) hs
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≤ ·)))

/-- Helper: if `(L : Multiset ℕ) = a1 + a2` with `L` sorted ascending, then
    `minSum L a2.card ≤ a2.sum ∧ a2.sum ≤ maxSum L a2.card`. -/
private lemma h2_sub_minSum_maxSum {L : List ℕ} {a1 a2 : Multiset ℕ}
    (hs : L.Pairwise (· ≤ ·)) (hsp : (L : Multiset ℕ) = a1 + a2) :
    minSum L a2.card ≤ a2.sum ∧ a2.sum ≤ maxSum L a2.card := by
  have hcard : a1.card + a2.card = L.length := by
    have := congrArg Multiset.card hsp; simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hsum : a1.sum + a2.sum = L.sum := by
    have := congrArg Multiset.sum hsp; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hsort := h2_sorted_sort_eq hs
  constructor
  · by_cases h0 : a2.card = 0
    · rw [h0]; simp [minSum]
    · have hle : a2 ≤ (L : Multiset ℕ) := by rw [hsp]; exact Multiset.le_add_left a2 a1
      have := minSum_le_submultiset_sum hle rfl (by omega)
      rwa [hsort] at this
  · have hcmpl := minSum_add_maxSum_compl L (k := L.length - a2.card) (by omega)
    rw [show L.length - (L.length - a2.card) = a2.card by omega] at hcmpl
    have hmn1 : minSum L (L.length - a2.card) ≤ a1.sum := by
      by_cases h0 : L.length - a2.card = 0
      · rw [h0]; simp [minSum]
      · have hle : a1 ≤ (L : Multiset ℕ) := by rw [hsp]; exact Multiset.le_add_right a1 a2
        have := minSum_le_submultiset_sum (k := L.length - a2.card) hle (by omega) (by omega)
        rwa [hsort] at this
    omega

/-- Helper: `w2 = v2` avoidance step for Branch C2-2 (keeps `h2_c2_gc_nondeg` fast and clean). -/
private lemma h2_c2_gc_avoid_eq {d p q s M wp vp w v sb sc d2_lo d2 w1 w2 v1 v2 : ℕ}
    {Lb Lc : List ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwv9 : 9 ≤ w + v) (hM2 : 2 ≤ M)
    (hsb_sc5 : 5 ≤ sb + sc) (hb_sum : sb + Lb.sum + w = d) (hc_sum : sc + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hdlo_cases : d2_lo = p ∨ d2_lo = sb + 1 ∨ d2_lo = sc + 1)
    (hd1 : d2_lo ≤ d2) (hd2 : d2 ≤ p + s)
    (hspb : (Lb : Multiset ℕ) = b1 + b2) (hspc : (Lc : Multiset ℕ) = c1 + c2)
    (hcd : b2.card + c2.card = p - 3)
    (hwb : w2 + sb + b2.sum = d2) (hvc : v2 + sc + c2.sum = d2)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (_hwv1 : 3 ≤ w1 + v1) (hweq : w2 = v2) :
    (∃ (d2' : ℕ) (b1' b2' c1' c2' : Multiset ℕ) (w1' w2' v1' v2' : ℕ),
      d2_lo ≤ d2' ∧ d2' ≤ p + s ∧
      (Lb : Multiset ℕ) = b1' + b2' ∧ (Lc : Multiset ℕ) = c1' + c2' ∧
      b2'.card + c2'.card = p - 3 ∧
      w2' + sb + b2'.sum = d2' ∧ v2' + sc + c2'.sum = d2' ∧
      w1' + w2' = w ∧ v1' + v2' = v ∧
      1 ≤ w1' ∧ 1 ≤ w2' ∧ 1 ≤ v1' ∧ 1 ≤ v2' ∧
      3 ≤ w1' + v1' ∧ w2' ≠ v2') ∨
    (∃ kb kc, kb ≤ Lb.length ∧ kc ≤ Lc.length ∧ kb + kc = p - 3 ∧
      minSum Lb kb = maxSum Lb kb ∧ sb + minSum Lb kb = sc + minSum Lc kc ∧
      (minSum Lc kc = maxSum Lc kc ∨ ∃ h : Lc ≠ [], w < Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos))) := by
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hLb_le_w : ∀ x ∈ Lb, x ≤ w := fun x hx => le_trans (hb_b x hx).2 hwp_w
  have hLc_le_v : ∀ z ∈ Lc, z ≤ v := fun z hz => le_trans (hc_b z hz).2 hvp_v
  have hgb : maxGapOk (w - 2) Lb := fun i hi => by
    have := hLb_ge2 (Lb[i]'(by omega)) (List.getElem_mem (by omega))
    have := hLb_le_w (Lb[i + 1]'hi) (List.getElem_mem hi); omega
  have hgc : maxGapOk (v - 2) Lc := fun i hi => by
    have := hLc_ge2 (Lc[i]'(by omega)) (List.getElem_mem (by omega))
    have := hLc_le_v (Lc[i + 1]'hi) (List.getElem_mem hi); omega
  have hkb_le : b2.card ≤ Lb.length := by
    have := congrArg Multiset.card hspb; simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  have hkc_le : c2.card ≤ Lc.length := by
    have := congrArg Multiset.card hspc; simp only [Multiset.coe_card, Multiset.card_add] at this; omega
  rcases h2_sub_minSum_maxSum hsb hspb with ⟨hmn_b, hmx_b⟩
  rcases h2_sub_minSum_maxSum hsc hspc with ⟨hmn_c, hmx_c⟩
  have hroom_down : d2_lo + (d2 - sb - b2.sum) - 1 ≤ d2 := by
    have hb2_2 : 2 * b2.card ≤ b2.sum :=
      h2_ms_ge_sum (fun x hx => hLb_ge2 x (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hx))))
    have hc2_2 : 2 * c2.card ≤ c2.sum :=
      h2_ms_ge_sum (fun z hz => hLc_ge2 z (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hz))))
    have hsb_ge_p : p ≤ sb + b2.sum := by clear * - hb2_2 hc2_2 hcd hsb_sc5 hwb hvc hweq; omega
    rcases hdlo_cases with h1 | h1 | h1 <;> (clear * - h1 hsb_ge_p hwb hvc hweq hw2; omega)
  by_cases hdn_b : minSum Lb b2.card < b2.sum
  · rcases h2_step_down_avoid_eq_any (w := w) (v := v) (sb := sb) (sc := sc) (c2 := c2)
        hsb hgb (by clear * - hwp3 hwp_w; omega) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
        hkb_le hd1 hd2 hdn_b hmx_b
        (by clear * - hwb hvc hweq; omega) (by clear * - hwb hww hw1 hw2; omega)
        (by clear * - hvc hvv hv1 hv2; omega) hroom_down with
      ⟨d2', b1', b2', w1', w2', v1', v2', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩
    exact Or.inl ⟨d2', b1', b2', c1, c2, w1', w2', v1', v2', h1, h2, h3, hspc, by omega, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15⟩
  · by_cases hdn_c : minSum Lc c2.card < c2.sum
    · rcases h2_step_down_avoid_eq_any (w := v) (v := w) (sb := sc) (sc := sb) (c2 := b2)
          hsc hgc (by clear * - hvp_v hwp3 hwp_lt_vp; omega) (by clear * - hwp3 hwp_w; omega)
          hkc_le hd1 hd2 hdn_c hmx_c
          (by clear * - hwb hvc hweq; omega) (by clear * - hvc hvv hv1 hv2; omega)
          (by clear * - hwb hww hw1 hw2; omega)
          (by clear * - hroom_down hwb hvc hweq; omega) with
        ⟨d2', c1', c2', v1', v2', w1', w2', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩
      exact Or.inl ⟨d2', b1, b2, c1', c2', w1', w2', v1', v2', h1, h2, hspb, h3, by omega, h6, h5, h8, h7, h11, h12, h9, h10, by omega, h15.symm⟩
    · have hb_eq_mn : b2.sum = minSum Lb b2.card := by clear * - hmn_b hdn_b; omega
      have hc_eq_mn : c2.sum = minSum Lc c2.card := by clear * - hmn_c hdn_c; omega
      by_cases hup_b : b2.sum < maxSum Lb b2.card
      · have hLb_ne : Lb ≠ [] := by intro h; subst h; simp [maxSum] at hup_b
        have hLb_rem1 : 1 ≤ Lb.length - b2.card := by
          by_contra h0; have hkeq : b2.card = Lb.length := by clear * - h0 hkb_le; omega
          rw [hkeq, show maxSum Lb Lb.length = Lb.sum by simp [maxSum]] at hup_b
          rw [hkeq, show minSum Lb Lb.length = Lb.sum by simp [minSum]] at hb_eq_mn
          omega
        set Mlast := Lb[Lb.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLb_ne) one_pos)
        set G := Mlast - 2
        have hG1 : 1 ≤ G := by
          by_contra h0
          have hM2' : Mlast ≤ 2 := by omega
          have hall2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            have h1 := list_getElem_mono_of_pairwise hsb (by omega : i ≤ Lb.length - 1) (by omega)
            have h2 := hLb_ge2 _ (List.getElem_mem hi); omega
          have hmn_e := list_length_mul_le_sum (L := Lb.take b2.card) (a := 2) (fun x hx => by rw [hall2 x (List.mem_of_mem_take hx)])
          have hmx_e := list_sum_le_length_mul (L := Lb.drop (Lb.length - b2.card)) (a := 2) (fun x hx => by rw [hall2 x (List.mem_of_mem_drop hx)])
          simp only [minSum, maxSum, List.length_take, List.length_drop] at hmn_e hmx_e hb_eq_mn hup_b
          omega
        have hMlast_wp : Mlast ≤ wp := (hb_b Mlast (List.getElem_mem _)).2
        have hgb_G : maxGapOk G Lb := fun i hi => by
          have h1 := hLb_ge2 (Lb[i]'(by omega)) (List.getElem_mem (by omega))
          have h2 := list_getElem_mono_of_pairwise hsb (by omega : i + 1 ≤ Lb.length - 1) (by omega)
          omega
        have hroom_up : d2 + G + 1 ≤ p + s + (d2 - sb - b2.sum) ∨ G + 1 ≤ d2 - sb - b2.sum := by
          left
          have hcmpl_b := minSum_add_maxSum_compl Lb (k := b2.card) hkb_le
          have hcmpl_c := minSum_add_maxSum_compl Lc (k := c2.card) hkc_le
          have hmx_b_ge : 2 * (Lb.length - b2.card) + G ≤ maxSum Lb (Lb.length - b2.card) := by
            set R := Lb.drop b2.card
            have hR_ne : R ≠ [] := by intro h; have := congrArg List.length h; simp [R] at this; omega
            have hR_last : R[R.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hR_ne) one_pos) = Mlast := by
              simp only [R, List.getElem_drop, List.length_drop]; congr 1; omega
            have hR_eq : R = R.dropLast ++ [Mlast] := by
              have := (List.dropLast_append_getLast hR_ne).symm
              simpa [List.getLast_eq_getElem, hR_last] using this
            have hR_s := list_length_mul_le_sum (L := R.dropLast) (a := 2)
              (fun x hx => hLb_ge2 x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx)))
            have hR_sum := congrArg List.sum hR_eq
            simp only [List.sum_append, List.sum_singleton] at hR_sum
            have hR_len : R.length = Lb.length - b2.card := List.length_drop
            have hRd_len : R.dropLast.length = R.length - 1 := List.length_dropLast
            have hmax_eq : maxSum Lb (Lb.length - b2.card) = R.sum := by
              simp only [maxSum, R, show Lb.length - (Lb.length - b2.card) = b2.card by omega]
            clear * - hR_s hR_sum hR_len hRd_len hmax_eq hLb_rem1 hG1 G; omega
          have hmx_c_ge : 2 * (Lc.length - c2.card) ≤ maxSum Lc (Lc.length - c2.card) :=
            maxSum_ge_two_mul hLc_ge2 (by omega)
          clear * - hcmpl_b hcmpl_c hmx_b_ge hmx_c_ge hb_eq_mn hc_eq_mn hcard hcd hkb_le hkc_le hb_sum hc_sum hpqs
            hwb hvc hweq hMlast_wp hwp_w hvp_v hwp_lt_vp hwv9 hq4 hqp hG1 G; omega
        rcases h2_step_up_avoid_eq_G (w := w) (v := v) (sb := sb) (sc := sc) (c2 := c2)
            hsb hgb_G hG1 (by clear * - hMlast_wp hwp_w G; omega)
            (by clear * - hMlast_wp hvp_v hwp_lt_vp G; omega) (by clear * - hwp3 hwp_w; omega)
            (by clear * - hvp_v hwp3 hwp_lt_vp; omega) hkb_le
            hd1 hd2 hmn_b hup_b (by clear * - hwb hvc hweq; omega) (by clear * - hwb hww hw1 hw2; omega)
            (by clear * - hvc hvv hv1 hv2; omega) hroom_up with
          ⟨d2', b1', b2', w1', w2', v1', v2', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩
        exact Or.inl ⟨d2', b1', b2', c1, c2, w1', w2', v1', v2', h1, h2, h3, hspc, by omega, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15⟩
      · have hb_const_k : minSum Lb b2.card = maxSum Lb b2.card := by clear * - hb_eq_mn hup_b hmx_b; omega
        by_cases hup_c : c2.sum < maxSum Lc c2.card ∧
            ∀ (h : Lc ≠ []), Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos) ≤ w
        · have hLc_ne : Lc ≠ [] := by intro h; subst h; simp [maxSum] at hup_c
          have hLc_rem1 : 1 ≤ Lc.length - c2.card := by
            by_contra h0; have hkeq : c2.card = Lc.length := by clear * - h0 hkc_le; omega
            have hlt := hup_c.1
            rw [hkeq, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]] at hlt
            rw [hkeq, show minSum Lc Lc.length = Lc.sum by simp [minSum]] at hc_eq_mn
            omega
          set Mlast := Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos)
          set Gc := Mlast - 2
          have hGc1 : 1 ≤ Gc := by
            by_contra h0
            have hM2' : Mlast ≤ 2 := by omega
            have hall2 : ∀ z ∈ Lc, z = 2 := fun z hz => by
              rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
              have h1 := list_getElem_mono_of_pairwise hsc (by omega : i ≤ Lc.length - 1) (by omega)
              have h2 := hLc_ge2 _ (List.getElem_mem hi); omega
            have hmn_e := list_length_mul_le_sum (L := Lc.take c2.card) (a := 2) (fun z hz => by rw [hall2 z (List.mem_of_mem_take hz)])
            have hmx_e := list_sum_le_length_mul (L := Lc.drop (Lc.length - c2.card)) (a := 2) (fun z hz => by rw [hall2 z (List.mem_of_mem_drop hz)])
            have hlt := hup_c.1
            simp only [minSum, maxSum, List.length_take, List.length_drop] at hmn_e hmx_e hc_eq_mn hlt
            omega
          have hMlast_le_w : Mlast ≤ w := hup_c.2 hLc_ne
          have hMlast_le_v : Mlast ≤ v := hLc_le_v Mlast (List.getElem_mem _)
          have hgc_G : maxGapOk Gc Lc := fun i hi => by
            have h1 := hLc_ge2 (Lc[i]'(by omega)) (List.getElem_mem (by omega))
            have h2 := list_getElem_mono_of_pairwise hsc (by omega : i + 1 ≤ Lc.length - 1) (by omega)
            omega
          have hroom_up : d2 + Gc + 1 ≤ p + s + (d2 - sc - c2.sum) ∨ Gc + 1 ≤ d2 - sc - c2.sum := by
            left
            have hcmpl_b := minSum_add_maxSum_compl Lb (k := b2.card) hkb_le
            have hcmpl_c := minSum_add_maxSum_compl Lc (k := c2.card) hkc_le
            have hmx_c_ge : 2 * (Lc.length - c2.card) + Gc ≤ maxSum Lc (Lc.length - c2.card) := by
              set R := Lc.drop c2.card
              have hR_ne : R ≠ [] := by intro h; have := congrArg List.length h; simp [R] at this; omega
              have hR_last : R[R.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hR_ne) one_pos) = Mlast := by
                simp only [R, List.getElem_drop, List.length_drop]; congr 1; omega
              have hR_eq : R = R.dropLast ++ [Mlast] := by
                have := (List.dropLast_append_getLast hR_ne).symm
                simpa [List.getLast_eq_getElem, hR_last] using this
              have hR_s := list_length_mul_le_sum (L := R.dropLast) (a := 2)
                (fun z hz => hLc_ge2 z (List.mem_of_mem_drop (List.mem_of_mem_dropLast hz)))
              have hR_sum := congrArg List.sum hR_eq
              simp only [List.sum_append, List.sum_singleton] at hR_sum
              have hR_len : R.length = Lc.length - c2.card := List.length_drop
              have hRd_len : R.dropLast.length = R.length - 1 := List.length_dropLast
              have hmax_eq : maxSum Lc (Lc.length - c2.card) = R.sum := by
                simp only [maxSum, R, show Lc.length - (Lc.length - c2.card) = c2.card by omega]
              clear * - hR_s hR_sum hR_len hRd_len hmax_eq hLc_rem1 hGc1 Gc; omega
            have hmx_b_ge : 2 * (Lb.length - b2.card) ≤ maxSum Lb (Lb.length - b2.card) :=
              maxSum_ge_two_mul hLb_ge2 (by omega)
            clear * - hcmpl_b hcmpl_c hmx_b_ge hmx_c_ge hb_eq_mn hc_eq_mn hcard hcd hkb_le hkc_le hb_sum hc_sum hpqs
              hwb hvc hweq hMlast_le_w hMlast_le_v hwv9 hq4 hqp hGc1 Gc; omega
          rcases h2_step_up_avoid_eq_G (w := v) (v := w) (sb := sc) (sc := sb) (c2 := b2)
              hsc hgc_G hGc1 (by clear * - hMlast_le_v Gc; omega)
              (by clear * - hMlast_le_w Gc; omega) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
              (by clear * - hwp3 hwp_w; omega) hkc_le
              hd1 hd2 hmn_c hup_c.1 (by clear * - hwb hvc hweq; omega) (by clear * - hvc hvv hv1 hv2; omega)
              (by clear * - hwb hww hw1 hw2; omega) hroom_up with
            ⟨d2', c1', c2', v1', v2', w1', w2', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15⟩
          exact Or.inl ⟨d2', b1, b2, c1', c2', w1', w2', v1', v2', h1, h2, hspb, h3, by omega, h6, h5, h8, h7, h11, h12, h9, h10, by omega, h15.symm⟩
        · right
          refine ⟨b2.card, c2.card, hkb_le, hkc_le, hcd, hb_const_k, by clear * - hb_eq_mn hc_eq_mn hwb hvc hweq; omega, ?_⟩
          by_cases h1 : c2.sum < maxSum Lc c2.card
          · right; push Not at hup_c; exact hup_c h1
          · left; clear * - hc_eq_mn h1 hmx_c; omega

/-- Branch C2-2 (`¬ (M ∣ all)`, GC-valid greedy `{M, y}` including `EMPTY_REM`, `9 ≤ w + v`):
    solves unconditionally via `h2_gc_shift` + `h2_c2_gc_avoid_eq`,
    returning EITHER a complete realization OR the exact fixed-equal obstruction for C2-3! -/
private lemma h2_c2_gc_nondeg {d p q s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwv9 : 9 ≤ w + v)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6) (hbf_cf_card : bf.card + cf.card = 2)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ z ∈ Lc, z < v)
    (hnot_sp1 : Lb = [] ∨ Lc = [] ∨ (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ z ∈ Lc, z + 2 ≤ v))
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x) ∧
        (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)))
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos)) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (∃ kb kc, kb ≤ Lb.length ∧ kc ≤ Lc.length ∧ kb + kc = p - 3 ∧
      minSum Lb kb = maxSum Lb kb ∧ bf.sum + minSum Lb kb = cf.sum + minSum Lc kc ∧
      (minSum Lc kc = maxSum Lc kc ∨ ∃ h : Lc ≠ [], w < Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos))) := by
  obtain ⟨sb, hsb_def⟩ : ∃ x, x = bf.sum := ⟨_, rfl⟩
  obtain ⟨sc, hsc_def⟩ : ∃ x, x = cf.sum := ⟨_, rfl⟩
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max p (max (sb + 1) (sc + 1)) := ⟨_, rfl⟩
  have hsb_sc : sb + sc = M + y := by
    rw [hsb_def, hsc_def]
    rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, _, _⟩ <;> simp
    omega
  have hd_le : Dlo ≤ p + s := by
    rw [hDlo_def, hsb_def, hsc_def]
    exact h2_c2_my_d2_lo_le hq4 hqp hs1 hpqs hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp
      hM2 hMy hndvd hb_sum hc_sum hcard hcases hLb0_vp
  have hhlo_both := h2_c2_my_hlo hq4 hqp hs1 hpqs hsb hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp
    hM2 hMy hb_sum hc_sum hcard (by rw [← hsb_def, ← hsc_def, ← hDlo_def]; exact hd_le) hcases hLb0_vp
  dsimp only at hhlo_both
  rw [← hsb_def, ← hsc_def, ← hDlo_def] at hhlo_both
  rcases hhlo_both with ⟨hhlo, hleft⟩
  have hDlo_b : p ≤ Dlo ∧ sb + 1 ≤ Dlo ∧ sc + 1 ≤ Dlo ∧ (Dlo = p ∨ Dlo = sb + 1 ∨ Dlo = sc + 1) := by
    rw [hDlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), by omega⟩
  have hsb_hi : bf.sum + 1 ≤ p + s := by rw [← hsb_def]; exact le_trans hDlo_b.2.1 hd_le
  have hsc_hi : cf.sum + 1 ≤ p + s := by rw [← hsc_def]; exact le_trans hDlo_b.2.2.1 hd_le
  have hhhi_both := h2_c2_my_hhi hq4 hqp hpqs hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp
    hM2 hwv9 hb_sum hc_sum hcard hsb_hi hsc_hi
  rw [← hsb_def, ← hsc_def] at hhhi_both
  rcases hhhi_both with ⟨hhhi, hright⟩
  have hb_sum' : sb + Lb.sum + w = d := by rw [hsb_def]; exact hb_sum
  have hc_sum' : sc + Lc.sum + v = d := by rw [hsc_def]; exact hc_sum
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hLb_ge1 : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by have := hLb_ge2 x hx; omega
  have hLc_ge1 : ∀ z ∈ Lc, 1 ≤ z := fun z hz => by have := hLc_ge2 z hz; omega
  have hLb_le_w : ∀ x ∈ Lb, x ≤ w := fun x hx => le_trans (hb_b x hx).2 hwp_w
  have hLc_le_v : ∀ z ∈ Lc, z ≤ v := fun z hz => le_trans (hc_b z hz).2 hvp_v
  have hgb : maxGapOk (w - 2) Lb := fun i hi => by
    have := hLb_ge2 (Lb[i]'(by omega)) (List.getElem_mem (by omega))
    have := hLb_le_w (Lb[i + 1]'hi) (List.getElem_mem hi); omega
  have hgc : maxGapOk (v - 2) Lc := fun i hi => by
    have := hLc_ge2 (Lc[i]'(by omega)) (List.getElem_mem (by omega))
    have := hLc_le_v (Lc[i + 1]'hi) (List.getElem_mem hi); omega
  have hhi_b : p + s ≤ Lb.sum + (w - 1) + sb := by clear * - hb_sum' hpqs hq4 hwp3 hwp_w; omega
  have hhi_c : p + s ≤ Lc.sum + (v - 1) + sc := by clear * - hc_sum' hpqs hq4 hvp_v hwp3 hwp_lt_vp; omega
  have hstep : ∀ d2, Dlo ≤ d2 → d2 < p + s →
      gcMinK Lb w (d2 + 1 - sb) + gcMinK Lc v (d2 + 1 - sc) ≤
      gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) + 1 := fun d2 hdl hdh => by
    have htb_step : d2 + 1 - sb = d2 - sb + 1 := by clear * - hdl hDlo_b; omega
    have htc_step : d2 + 1 - sc = d2 - sc + 1 := by clear * - hdl hDlo_b; omega
    rw [htb_step, htc_step]
    have htb_hi : d2 - sb + 1 ≤ Lb.sum + (w - 1) := by clear * - hdh hhi_b hdl hDlo_b; omega
    have htc_hi : d2 - sc + 1 ≤ Lc.sum + (v - 1) := by clear * - hdh hhi_c hdl hDlo_b; omega
    rcases hnot_sp1 with hLb0 | hLc0 | ⟨x, hx, hx2⟩ | ⟨z, hz, hz2⟩
    · subst hLb0
      have h0a : gcMinK [] w (d2 - sb + 1) = 0 := by
        have := (gcMinK_spec (L := []) (w := w) (t := d2 - sb + 1) htb_hi).1
        simp at this; omega
      have h0b : gcMaxK [] w (d2 - sb) = 0 := by simp [gcMaxK]
      have h2 := gcMinK_step_le hLc_ge1 (w := v) (t := d2 - sc) htc_hi
      have h3 := gcMinK_le_gcMaxK hsc hLc_ge1 hLc_le_v (t := d2 - sc) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
        (by clear * - hdl hDlo_b; omega) (by clear * - htc_hi; omega) hnot_all_c
      clear * - h0a h0b h2 h3; omega
    · subst hLc0
      have h0a : gcMinK [] v (d2 - sc + 1) = 0 := by
        have := (gcMinK_spec (L := []) (w := v) (t := d2 - sc + 1) htc_hi).1
        simp at this; omega
      have h0b : gcMaxK [] v (d2 - sc) = 0 := by simp [gcMaxK]
      have h2 := gcMinK_step_le hLb_ge1 (w := w) (t := d2 - sb) htb_hi
      have h3 := gcMinK_le_gcMaxK hsb hLb_ge1 hLb_le_w (t := d2 - sb) (by clear * - hwp3 hwp_w; omega)
        (by clear * - hdl hDlo_b; omega) (by clear * - htb_hi; omega) hnot_all_b
      clear * - h0a h0b h2 h3; omega
    · have hLb_ne : Lb ≠ [] := List.ne_nil_of_mem hx
      have hhd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) + 1 + 1 ≤ w := by
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi; omega
      have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d2 - sb) (by clear * - hwp3 hwp_w; omega)
        hLb_le_w hhd (by clear * - hdl hDlo_b; omega) htb_hi
      have h2 := gcMinK_step_le hLc_ge1 (w := v) (t := d2 - sc) htc_hi
      have h3 := gcMinK_le_gcMaxK hsc hLc_ge1 hLc_le_v (t := d2 - sc) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
        (by clear * - hdl hDlo_b; omega) (by clear * - htc_hi; omega) hnot_all_c
      clear * - h1 h2 h3; omega
    · have hLc_ne : Lc ≠ [] := List.ne_nil_of_mem hz
      have hhd : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) + 1 + 1 ≤ v := by
        rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi; omega
      have h1 := head_super_crossing hsc hLc_ne (Δ := 1) (t := d2 - sc) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
        hLc_le_v hhd (by clear * - hdl hDlo_b; omega) htc_hi
      have h2 := gcMinK_step_le hLb_ge1 (w := w) (t := d2 - sb) htb_hi
      have h3 := gcMinK_le_gcMaxK hsb hLb_ge1 hLb_le_w (t := d2 - sb) (by clear * - hwp3 hwp_w; omega)
        (by clear * - hdl hDlo_b; omega) (by clear * - htb_hi; omega) hnot_all_b
      clear * - h1 h2 h3; omega
  rcases h2_gc_shift hsb hsc hLb_ge1 hLc_ge1 hLb_le_w hLc_le_v hnot_all_b hnot_all_c hgb hgc
      (by clear * - hwp3 hwp_w; omega) (by clear * - hvp_v hwp3 hwp_lt_vp; omega)
      (by clear * - hwv9; omega) hd_le hDlo_b.2.1 hDlo_b.2.2.1 hhi_b hhi_c hstep hhlo hhhi
      (fun heq => (hleft heq).imp id Or.inl) (fun heq => (hright heq).imp id Or.inl) with
    ⟨d2, b1, b2, c1, c2, w1, w2, v1, v2, hd1, hd2, hspb, hspc, hcd, hwb, hvc, hww, hvv,
      hw1, hw2, hv1, hv2, hwv1, _⟩
  have hfinish : ∀ (d2' : ℕ) (b1' b2' c1' c2' : Multiset ℕ) (w1' w2' v1' v2' : ℕ),
      Dlo ≤ d2' → d2' ≤ p + s →
      (Lb : Multiset ℕ) = b1' + b2' → (Lc : Multiset ℕ) = c1' + c2' →
      b2'.card + c2'.card = p - 3 →
      w2' + sb + b2'.sum = d2' → v2' + sc + c2'.sum = d2' →
      w1' + w2' = w → v1' + v2' = v →
      1 ≤ w1' → 1 ≤ w2' → 1 ≤ v1' → 1 ≤ v2' →
      3 ≤ w1' + v1' → w2' ≠ v2' →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        x * y * z = 1 ∧ Transitive x y z :=
    fun d2' b1' b2' c1' c2' w1' w2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      h2_c2_my_glue hq4 hqp hs1 hpqs hM2 hndvd hM_in hy_in hbf_M hcf_M
        (fun x hx => (hb_b x hx).1) (fun z hz => (hc_b z hz).1)
        hbf_cf_card hb_sum hc_sum hcard h3 h4 h5
        (le_trans hDlo_b.1 h1) h2 (by rw [← hsb_def]; exact h6) (by rw [← hsc_def]; exact h7)
        h8 h9 h10 h11 h12 h13 h14 h15
  by_cases hne : w2 ≠ v2
  · exact Or.inl (hfinish d2 b1 b2 c1 c2 w1 w2 v1 v2 hd1 hd2 hspb hspc hcd
      (by omega) (by omega) hww hvv hw1 hw2 hv1 hv2 hwv1 hne)
  · rcases h2_c2_gc_avoid_eq hq4 hqp hpqs hsb hsc hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwv9 hM2
        (by clear * - hsb_sc hM2 hMy; omega) hb_sum' hc_sum' hcard hDlo_b.2.2.2 hd1 hd2
        hspb hspc hcd (by omega) (by omega) hww hvv hw1 hw2 hv1 hv2 hwv1 (not_ne_iff.mp hne) with
      ⟨d2', b1', b2', c1', c2', w1', w2', v1', v2', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ | hobs
    · exact Or.inl (hfinish d2' b1' b2' c1' c2' w1' w2' v1' v2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
    · rw [hsb_def, hsc_def] at hobs; exact Or.inr hobs

-- =========================================================================
-- Section 5b: Piece C2 Part 3 (Universal FIXED_EQ, w+v<=8, BOTH_SP1, B_ALLW/C_ALLV, H4)
-- =========================================================================

/-- Unconditional arithmetic identity `wp + vp ≤ s + 6` for `b = w ::ₘ wp ::ₘ Lb2`,
    `c = v ::ₘ vp ::ₘ Lc2` (`∀ ≥ 2`, `b.card + c.card = p + q - 2`, `p + q + s = d`). -/
private lemma h2_c2_wp_vp_le_s {d p q s wp vp w v : ℕ} {Lb2 Lc2 : List ℕ}
    (hpqs : p + q + s = d)
    (hLb2 : ∀ x ∈ Lb2, 2 ≤ x) (hLc2 : ∀ y ∈ Lc2, 2 ≤ y)
    (hwp_w : wp ≤ w) (hvp_v : vp ≤ v)
    (hbs : Lb2.sum + wp + w = d) (hcs : Lc2.sum + vp + v = d)
    (hlen : Lb2.length + Lc2.length = p + q - 6) :
    wp + vp ≤ s + 6 := by
  have hb2 : 2 * Lb2.length ≤ Lb2.sum := by
    have := list_length_mul_le_sum (L := Lb2) (a := 2) hLb2; omega
  have hc2 : 2 * Lc2.length ≤ Lc2.sum := by
    have := list_length_mul_le_sum (L := Lc2) (a := 2) hLc2; omega
  clear * - hpqs hb2 hc2 hwp_w hvp_v hbs hcs hlen; omega

/-- For a sorted list `L` with `0 < k < L.length` and `L[0] < L[L.length - 1]`, `minSum L k < maxSum L k`. -/
private lemma h2_minSum_lt_maxSum_of_nonconst {L : List ℕ} {k : ℕ}
    (hs : L.Pairwise (· ≤ ·)) (hk0 : 0 < k) (hk_lt : k < L.length)
    (hstrict : L[0]'(by omega) < L[L.length - 1]'(by omega)) :
    minSum L k < maxSum L k := by
  have h1 : ∀ i, (hi : i < k) → L[i]'(by omega) ≤ L[L.length - k + i]'(by omega) :=
    fun i hi => list_getElem_mono_of_pairwise hs (by omega) (by omega)
  have hex_gt : ∃ j, ∃ hj : j < L.length, L[0]'(by omega) < L[j]'hj :=
    ⟨L.length - 1, by omega, hstrict⟩
  rcases Nat.find_spec hex_gt with ⟨hj_lt, hj_gt⟩
  set j0 := Nat.find hex_gt
  have hj_gt' : L[0]'(by omega) < L[j0]'hj_lt := hj_gt
  have hj0_pos : 0 < j0 := by
    by_contra h00
    have hj0_0 : j0 = 0 := by omega
    have hlt0 : L[0]'(by omega) < L[0]'(by omega) := by simp only [hj0_0] at hj_gt'; exact hj_gt'
    exact lt_irrefl _ hlt0
  have hstrict_i : ∃ i, ∃ hi : i < k, L[i]'(by omega) < L[L.length - k + i]'(by omega) := by
    by_contra hall; push Not at hall
    by_cases hj_le : j0 < L.length - k
    · have h0 := hall 0 (by omega)
      simp only [add_zero] at h0
      have h2 : L[j0]'hj_lt ≤ L[L.length - k]'(by omega) :=
        list_getElem_mono_of_pairwise hs (by omega) (by omega)
      omega
    · have hi_lt : j0 - (L.length - k) < k := by omega
      have h1' := hall (j0 - (L.length - k)) hi_lt
      have hidx : L.length - k + (j0 - (L.length - k)) = j0 := by omega
      have hprev : L[j0 - (L.length - k)]'(by omega) ≤ L[0]'(by omega) := by
        by_contra hgt_p
        exact Nat.find_min hex_gt (m := j0 - (L.length - k)) (by omega) ⟨by omega, by omega⟩
      have h1'' : L[j0]'hj_lt ≤ L[j0 - (L.length - k)]'(by omega) := by simpa [hidx] using h1'
      omega
  rcases hstrict_i with ⟨i0, hi0, hstr⟩
  have hsum_le : ∀ (A B : List ℕ), (hlen : A.length = B.length) →
      (∀ i, (hi : i < A.length) → A[i]'hi ≤ B[i]'(by omega)) → A.sum ≤ B.sum := by
    intro A; induction A with
    | nil => intro B hlen _; cases B with | nil => exact le_rfl | cons _ _ => simp at hlen
    | cons a as ih =>
      intro B hlen hle; cases B with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.sum_cons]
        have h0 := hle 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hrest := ih bs (by simp at hlen; omega) (fun j hj => by
          have := hle (j + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using this)
        omega
  have hsum_lt : ∀ (A B : List ℕ), (hlen : A.length = B.length) →
      (∀ i, (hi : i < A.length) → A[i]'hi ≤ B[i]'(by omega)) →
      (∃ i, ∃ hi : i < A.length, A[i]'hi < B[i]'(by omega)) → A.sum < B.sum := by
    intro A; induction A with
    | nil => intro B _ _ ⟨i, hi, _⟩; simp at hi
    | cons a as ih =>
      intro B hlen hle ⟨i, hi, hlt'⟩; cases B with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.sum_cons]
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hlt'
          have hrest := hsum_le as bs (by simp at hlen; omega) (fun j hj => by
            have := hle (j + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ] using this)
          omega
        | succ j =>
          have h0 := hle 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          simp only [List.getElem_cons_succ] at hlt'
          have hrest := ih bs (by simp at hlen; omega)
            (fun m hm => by
              have := hle (m + 1) (by simp; omega)
              simpa only [List.getElem_cons_succ] using this)
            ⟨j, by simp at hi; omega, hlt'⟩
          omega
  dsimp only [minSum, maxSum]
  have hlenA : (L.take k).length = k := by simp [List.length_take]; omega
  have hlenB : (L.drop (L.length - k)).length = k := by simp [List.length_drop]; omega
  refine hsum_lt (L.take k) (L.drop (L.length - k)) (by omega) ?_ ?_
  · intro i hi
    simp only [List.getElem_take, List.getElem_drop]
    exact h1 i (by omega)
  · refine ⟨i0, by omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    exact hstr

/-- Helper: if `x ∈ b`, `b = w ::ₘ x ::ₘ r` (`∀ u ∈ r, 2 ≤ u ∧ u ≤ x`), `x ≤ w`, `r ≠ 0`,
    and `∃ u ∈ x ::ₘ r, u < w`, then `b.erase x = w ::ₘ r` is non-constant with the same spread. -/
private lemma h2_erase_wp_spread {w wp : ℕ} {r : Multiset ℕ}
    (hr_ne : r ≠ 0) (hr_le : ∀ u ∈ r, u ≤ wp) (hwp_w : wp ≤ w)
    (hlt : ∃ u ∈ (wp ::ₘ r), u < w) :
    (∃ u ∈ (w ::ₘ r), ∃ t ∈ (w ::ₘ r), u < t) ∧
    ((∃ u ∈ (w ::ₘ wp ::ₘ r), ∃ t ∈ (w ::ₘ wp ::ₘ r), u + 2 ≤ t) →
      ∃ u ∈ (w ::ₘ r), ∃ t ∈ (w ::ₘ r), u + 2 ≤ t) := by
  rcases Multiset.exists_mem_of_ne_zero hr_ne with ⟨u0, hu0⟩
  have hnc : ∃ u ∈ (w ::ₘ r), ∃ t ∈ (w ::ₘ r), u < t := by
    rcases hlt with ⟨u, hu, huw⟩
    rcases Multiset.mem_cons.mp hu with rfl | hu'
    · exact ⟨u0, Multiset.mem_cons_of_mem hu0, w, Multiset.mem_cons_self _ _,
        lt_of_le_of_lt (hr_le u0 hu0) huw⟩
    · exact ⟨u, Multiset.mem_cons_of_mem hu', w, Multiset.mem_cons_self _ _, huw⟩
  refine ⟨hnc, fun hsp2 => ?_⟩
  rcases hsp2 with ⟨u, hu, t, ht, hut⟩
  have ht_le : t ≤ w := by
    rcases Multiset.mem_cons.mp ht with rfl | ht1
    · exact le_rfl
    · rcases Multiset.mem_cons.mp ht1 with rfl | ht2
      · exact hwp_w
      · exact le_trans (hr_le t ht2) hwp_w
  rcases Multiset.mem_cons.mp hu with rfl | hu1
  · omega
  · rcases Multiset.mem_cons.mp hu1 with rfl | hu2
    · exact ⟨u0, Multiset.mem_cons_of_mem hu0, w, Multiset.mem_cons_self _ _,
        by have := hr_le u0 hu0; omega⟩
    · exact ⟨u, Multiset.mem_cons_of_mem hu2, w, Multiset.mem_cons_self _ _, by omega⟩

/-- Helper: `wp = 3 ∧ ∀ z ∈ c2, z = 2` branch of `h2_c2_eq_universal`. -/
private lemma h2_c2_eq_wp3_all2 {d f1 f2 s vp w v : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hvp4 : 4 ≤ vp) (hvp_v : vp ≤ v)
    (hb_nc : ∃ u ∈ (w ::ₘ (b1 + b2)), ∃ t ∈ (w ::ₘ (b1 + b2)), u < t)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hb1_3 : ∀ u ∈ b1, u ≤ 3) (hb2_3 : ∀ u ∈ b2, u ≤ 3)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_eq2 : ∀ u ∈ c2, u = 2)
    (h3_in : 3 ∈ b2) (hvp_in : vp ∈ c1 + c2)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hc2_2 : ∀ u ∈ c2, 2 ≤ u := fun u hu => by rw [hc2_eq2 u hu]
  have hc2_s : c2.sum = 2 * c2.card := by
    have h1 : c2 = Multiset.replicate c2.card 2 := Multiset.eq_replicate.mpr ⟨rfl, hc2_eq2⟩
    conv_lhs => rw [h1]
    simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hb2_ge3 : 3 ≤ b2.sum := by
    have := Multiset.cons_erase h3_in
    have hs := congrArg Multiset.sum this
    simp only [Multiset.sum_cons] at hs; omega
  have hc2_ne : c2 ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at heq_sum; omega
  have h2_in_c2 : 2 ∈ c2 := by
    rcases Multiset.exists_mem_of_ne_zero hc2_ne with ⟨u, hu⟩
    rwa [hc2_eq2 u hu] at hu
  have hvp_in_c1 : vp ∈ c1 := by
    rcases Multiset.mem_add.mp hvp_in with h1 | h2
    · exact h1
    · have := hc2_eq2 vp h2; omega
  have h2_b2_s : f2 ≤ b2.sum := by
    have hb2_eq := (Multiset.cons_erase h3_in).symm
    have h3_in_er : ∃ u ∈ b2.erase 3, u = 3 := by
      by_contra hno; push Not at hno
      have hall2 : ∀ u ∈ b2.erase 3, u = 2 := fun u hu => by
        have h1 := hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
        have h2 := hb2_3 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
        have h3 := hno u hu; omega
      have her_s : (b2.erase 3).sum = 2 * (b2.erase 3).card := by
        have h1 : b2.erase 3 = Multiset.replicate (b2.erase 3).card 2 :=
          Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
        conv_lhs => rw [h1]
        simp [Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
      have htot := congrArg Multiset.sum hb2_eq
      simp only [Multiset.sum_cons] at htot
      omega
    rcases h3_in_er with ⟨u, hu, rfl⟩
    have hb2_ge : 2 * b2.card + 2 ≤ b2.sum := by
      have h1 := (Multiset.cons_erase hu).symm
      have h2 := h2_ms_ge_sum (m := (b2.erase 3).erase 3) (k := 2)
        (fun x hx => hb2_2 x (hb2_eq ▸ Multiset.mem_cons_of_mem (h1 ▸ Multiset.mem_cons_of_mem hx)))
      have hc1 := congrArg Multiset.card hb2_eq
      have hc2' := congrArg Multiset.card h1
      have hs1' := congrArg Multiset.sum hb2_eq
      have hs2' := congrArg Multiset.sum h1
      simp only [Multiset.card_cons, Multiset.sum_cons] at hc1 hc2' hs1' hs2'
      omega
    clear * - hb2_ge hc2_s hcard2 heq_sum; omega
  have hbc1_diff : b1.sum + w = c1.sum + v := by omega
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  have hc1_vp : 2 * c1.card + (vp - 2) ≤ c1.sum := by
    have h1 := (Multiset.cons_erase hvp_in_c1).symm
    have h2 := h2_ms_ge_sum (m := c1.erase vp) (k := 2)
      (fun u hu => hc1_2 u (h1 ▸ Multiset.mem_cons_of_mem hu))
    have hc' := congrArg Multiset.card h1
    have hs' := congrArg Multiset.sum h1
    simp only [Multiset.card_cons, Multiset.sum_cons] at hc' hs'
    clear * - h2 hc' hs' hvp4; omega
  have h32_glue : ∀ (d2' w1' w2' v1' v2' : ℕ),
      f1 ≤ d2' → d2' ≤ f1 + s →
      w2' + (3 + b1.sum) = d2' → v2' + (2 + c1.sum) = d2' →
      w1' + w2' = w → v1' + v2' = v →
      1 ≤ w1' → 1 ≤ w2' → 1 ≤ v1' → 1 ≤ v2' →
      3 ≤ w1' + v1' → w2' ≠ v2' →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (b1 + b2) ∧
        fullCycleType Z = v ::ₘ (c1 + c2) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z :=
    fun d2' w1' w2' v1' v2' hd1 hd2 hwb hvc hww hvv hw1 hw2 hv1 hv2 hwv1 hne => by
      have hb2_eq := (Multiset.cons_erase h3_in).symm
      have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
      have hb2_er_s : (b2.erase 3).sum + 3 = b2.sum := by
        have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
      have hc2_er_s : (c2.erase 2).sum + 2 = c2.sum := by
        have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
      have hb2_er_c : (b2.erase 3).card + 1 = b2.card := by
        have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
      have hc2_er_c : (c2.erase 2).card + 1 = c2.card := by
        have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
      have h2g : 2 * ((3 ::ₘ b1) + (2 ::ₘ c1)).gcd ≤ 2 := by
        apply h2_two_mul_gcd_le_of_nondiv (M := 2) (y := 3) le_rfl
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 2 c1)))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 3 b1))) (by decide)
      have ht2 : HasR1Edge d2' f1 (w2' ::ₘ 3 ::ₘ b1) (v2' ::ₘ 2 ::ₘ c1) w2' v2' := by
        have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2') (w := w2') (v := v2') (M := 2)
          (br := 3 ::ₘ b1) (cr := 2 ::ₘ c1) hw2 hv2 hne le_rfl
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb1_2 u hu')
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc1_2 u hu')
          (by simp only [Multiset.sum_cons]; omega) (by simp only [Multiset.sum_cons]; omega) h2g
        rwa [show (3 ::ₘ b1).card + (2 ::ₘ c1).card + 1 = f1 by simp only [Multiset.card_cons]; omega] at hr
      have hgl := h2_direct_glue (d := d) (f1 := f2) (f2 := f1) (s := s) (w := w) (v := v)
        (w1 := w1') (w2 := w2') (v1 := v1') (v2 := v2') (d2 := d2')
        (b1 := b2.erase 3) (b2 := 3 ::ₘ b1) (c1 := c2.erase 2) (c2 := 2 ::ₘ c1)
        hf2 hf1 hs1 (by omega) hd1 hd2 hw1 hw2 hv1 hv2 hww hvv hwv1
        (fun u hu => by have := hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
        (fun u hu => by have := hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
        (by clear * - hb_sum hb2_er_s hwb hww; omega)
        (by clear * - hc_sum hc2_er_s hvc hvv; omega)
        (by simp only [Multiset.card_cons]; omega) ht2
      refine h2_real_cast rfl (Multiset.cons_swap f2 f1 _) ?_ ?_ hgl
      · conv_rhs => rw [hb2_eq]
        simp only [← Multiset.singleton_add]; ac_rfl
      · conv_rhs => rw [hc2_eq]
        simp only [← Multiset.singleton_add]; ac_rfl
  by_cases hw4 : 4 ≤ w
  · by_cases hw_lt_v : w < v
    · exact h32_glue (b1.sum + 4) (w - 1) 1 (w - 2) (v - w + 2)
        (by clear * - hbc1_diff h2b1 hc1_vp hvp4 hcard1 hw_lt_v; omega)
        (by clear * - h2_b2_s hb_sum hpqs hw4; omega)
        (by omega) (by clear * - hbc1_diff hw_lt_v; omega)
        (by omega) (by clear * - hw_lt_v hw4; omega)
        (by omega) le_rfl (by omega) (by clear * - hw_lt_v; omega)
        (by omega) (by clear * - hw_lt_v; omega)
    · by_cases hw_eq_v : w = v
      · exact h32_glue (b1.sum + 4) (w - 1) 1 (v - 2) 2
          (by clear * - hbc1_diff h2b1 hc1_vp hvp4 hcard1 hw_eq_v; omega)
          (by clear * - h2_b2_s hb_sum hpqs hw4; omega)
          (by omega) (by clear * - hbc1_diff hw_eq_v; omega)
          (by omega) (by clear * - hw_eq_v hw4; omega)
          (by omega) le_rfl (by clear * - hw_eq_v hw4; omega) (by omega)
          (by clear * - hw_eq_v hw4; omega) (by decide)
      · by_cases hw_v1 : w = v + 1
        · have hb2_eq := (Multiset.cons_erase h3_in).symm
          have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
          have hbr := h2_eq_bridge_opWB (d := d) (f1 := f2) (f2 := f1) (s := s) (w := w) (v := v)
            (x := 3) (z := vp) (b1 := b2.erase 3) (b2 := 3 ::ₘ b1)
            (c1 := c2.erase 2) (c2 := 2 ::ₘ c1)
            hf2 hf1 hs1 (by omega) hw3 (by omega) le_rfl (by omega) (by simp)
            (fun u hu => hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu))
            (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb1_2 u hu')
            (fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu))
            (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc1_2 u hu')
            (Multiset.mem_cons_self 3 b1) (Multiset.mem_cons_of_mem hvp_in_c1)
            (by simp only [Multiset.card_cons]; omega)
            (by
              have h1 := congrArg Multiset.card hb2_eq; have h2 := congrArg Multiset.card hc2_eq
              simp only [Multiset.card_cons] at h1 h2; omega)
            (by simp only [Multiset.sum_cons]; clear * - hbc1_diff hw_v1; omega)
            (by
              have h1 := congrArg Multiset.sum hb2_eq
              simp only [Multiset.sum_cons] at h1 ⊢; clear * - h1 hb_sum; omega)
            (by
              have h1 := congrArg Multiset.sum hc2_eq
              simp only [Multiset.sum_cons] at h1 ⊢; clear * - h1 hc_sum; omega)
          refine h2_real_cast rfl (Multiset.cons_swap f2 f1 _) ?_ ?_ hbr
          · conv_rhs => rw [hb2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
          · conv_rhs => rw [hc2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
        · exact h32_glue (c1.sum + 3) v (w - v) (v - 1) 1
            (by clear * - hbc1_diff h2b1 hc1_vp hvp4 hcard1 hw_lt_v hw_eq_v hw_v1; omega)
            (by clear * - h2_b2_s hc_sum heq_sum hpqs hvp4 hvp_v; omega)
            (by clear * - hbc1_diff hw_lt_v hw_eq_v hw_v1; omega) (by omega)
            (by clear * - hw_lt_v hw_eq_v hw_v1; omega) (by clear * - hvp4 hvp_v; omega)
            (by clear * - hvp4 hvp_v; omega) (by clear * - hw_lt_v hw_eq_v hw_v1; omega)
            (by clear * - hvp4 hvp_v; omega) le_rfl
            (by clear * - hvp4 hvp_v; omega) (by clear * - hw_lt_v hw_eq_v hw_v1; omega)
  · have hw_eq3 : w = 3 := by clear * - hw3 hw4; omega
    by_cases hS_gt : f2 + 1 ≤ b2.sum
    · exact h32_glue (b1.sum + 4) 2 1 1 (v - 1)
        (by clear * - hbc1_diff h2b1 hc1_vp hvp4 hcard1 hw_eq3 hvp_v; omega)
        (by clear * - hS_gt hb_sum hpqs hw_eq3; omega)
        (by omega) (by clear * - hbc1_diff hw_eq3 hvp4 hvp_v; omega)
        (by omega) (by clear * - hvp4 hvp_v; omega)
        (by omega) le_rfl le_rfl (by clear * - hvp4 hvp_v; omega)
        (by omega) (by clear * - hvp4 hvp_v; omega)
    · have hS_eq : b2.sum = f2 := by clear * - h2_b2_s hS_gt; omega
      have hv45_solve : 2 ∈ b1 → (v = 4 ∨ v = 5) →
          ∃ X Y Z : Perm (Fin d),
            fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
            fullCycleType Y = w ::ₘ (b1 + b2) ∧
            fullCycleType Z = v ::ₘ (c1 + c2) ∧
            X * Y * Z = 1 ∧ Transitive X Y Z := fun h2_in_b1 hv_45 => by
        have hb2_eq := (Multiset.cons_erase h3_in).symm
        have hc1_eq := (Multiset.cons_erase hvp_in_c1).symm
        have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
        have hb1_eq := (Multiset.cons_erase h2_in_b1).symm
        have hb2_er_s : (b2.erase 3).sum + 3 = b2.sum := by
          have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
        have hc1_er_s : (c1.erase vp).sum + vp = c1.sum := by
          have := congrArg Multiset.sum hc1_eq; simp only [Multiset.sum_cons] at this; omega
        have hc2_er_s : (c2.erase 2).sum + 2 = c2.sum := by
          have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
        have hb1_er_s : (b1.erase 2).sum + 2 = b1.sum := by
          have := congrArg Multiset.sum hb1_eq; simp only [Multiset.sum_cons] at this; omega
        have hb2_er_c : (b2.erase 3).card + 1 = b2.card := by
          have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
        have hc1_er_c : (c1.erase vp).card + 1 = c1.card := by
          have := congrArg Multiset.card hc1_eq; simp only [Multiset.card_cons] at this; omega
        have hc2_er_c : (c2.erase 2).card + 1 = c2.card := by
          have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
        have hb1_er_c : (b1.erase 2).card + 1 = b1.card := by
          have := congrArg Multiset.card hb1_eq; simp only [Multiset.card_cons] at this; omega
        by_cases hvp4' : vp = 4
        · have h2_in_c2er : 2 ∈ c2.erase 2 := by
            have hne : c2.erase 2 ≠ 0 := by
              intro h; rw [h, Multiset.card_zero] at hc2_er_c
              clear * - hc2_er_c hc2_s heq_sum hS_eq hf2; omega
            rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
            rwa [hc2_eq2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu)] at hu
          have hc2_eq2' := (Multiset.cons_erase h2_in_c2er).symm
          set c2'' := (c2.erase 2).erase 2
          have hc2''_s : c2''.sum + 4 = c2.sum := by
            have := congrArg Multiset.sum hc2_eq2'; simp only [Multiset.sum_cons] at this; clear * - this hc2_er_s; omega
          have hc2''_c : c2''.card + 2 = c2.card := by
            have := congrArg Multiset.card hc2_eq2'; simp only [Multiset.card_cons] at this; clear * - this hc2_er_c; omega
          set b2' := 2 ::ₘ b2.erase 3
          have hdiff : (2 ::ₘ c2'').sum + 1 = b2'.sum := by
            dsimp only [b2']; simp only [Multiset.sum_cons]; clear * - hb2_er_s hc2''_s heq_sum hS_eq hf2; omega
          have ht2 : HasR1Edge f2 (f2 - 1) (1 ::ₘ b2') (2 ::ₘ (vp - 3 + 1) ::ₘ c2'') 1 2 := by
            rw [show vp - 3 + 1 = 2 by omega]
            have hr := h2_hasR1Edge_h0_of_diff_one (d2 := f2) (w2 := 1) (v2 := 2)
              (b2 := b2') (c2 := 2 ::ₘ c2'') le_rfl (by decide)
              (fun u hu => by
                rcases Multiset.mem_cons.mp hu with rfl | hu'; decide
                exact hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu'))
              (fun u hu => by
                rcases Multiset.mem_cons.mp hu with rfl | hu'; decide
                exact hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem (hc2_eq2' ▸ Multiset.mem_cons_of_mem hu')))
              (by dsimp only [b2']; simp only [Multiset.sum_cons]; clear * - hb2_er_s hS_eq hf2; omega)
              (by simp only [Multiset.sum_cons]; clear * - hc2''_s heq_sum hS_eq hf2; omega)
              (Or.inr hdiff)
            rwa [show b2'.card + (2 ::ₘ c2'').card + 1 = f2 - 1 by
              dsimp only [b2']; simp only [Multiset.card_cons]; clear * - hb2_er_c hc2''_c hcard2 hf2; omega] at hr
          have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := 3) (y0 := vp)
            (w := 3) (v := v) (w1 := 2) (w2 := 1) (v1 := v - 2) (v2 := 2) (d2 := f2)
            (b1 := b1.erase 2) (b2 := b2') (c1 := 2 ::ₘ 2 ::ₘ c1.erase vp) (c2 := c2'')
            hf1 hf2 hs1 hpqs le_rfl (by omega) (by simp)
            (by clear * - hf2; omega)
            (by clear * - hs1 hf2; omega)
            (by decide) le_rfl (by clear * - hvp4 hvp_v; omega) (by decide)
            rfl (by clear * - hvp4 hvp_v; omega) (by clear * - hvp4 hvp_v; omega)
            (fun u hu => by have := hb1_2 u (hb1_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu1; decide
              rcases Multiset.mem_cons.mp hu1 with rfl | hu2; decide
              have := hc1_2 u (hc1_eq ▸ Multiset.mem_cons_of_mem hu2); omega)
            (by clear * - hb_sum hb1_er_s hS_eq hw_eq3; omega)
            (by simp only [Multiset.sum_cons]; clear * - hc_sum hc1_er_s heq_sum hS_eq hvp4' hv_45; omega)
            (by simp only [Multiset.card_cons]; clear * - hb1_er_c hc1_er_c hcard1; omega) ht2
          refine h2_real_cast rfl rfl ?_ ?_ hgl
          · dsimp only [b2']; conv_rhs => rw [hw_eq3, hb1_eq, hb2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
          · have hc2_2eq : c2 = 2 ::ₘ 2 ::ₘ c2'' := by rw [hc2_eq, hc2_eq2']
            conv_rhs => rw [hc1_eq, hc2_2eq]
            simp only [← Multiset.singleton_add]; ac_rfl
        · have hvp5 : vp = 5 := by clear * - hvp4 hvp_v hv_45 hvp4'; omega
          have hv5 : v = 5 := by clear * - hvp5 hvp_v hv_45; omega
          set d2' := b1.sum + 1
          have h2g : 2 * (b1 + (3 ::ₘ 2 ::ₘ c1.erase vp)).gcd ≤ 2 := by
            apply h2_two_mul_gcd_le_of_nondiv (M := 2) (y := 3) le_rfl
              (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self 2 _))))
              (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 3 _))) (by decide)
          have ht2 : HasR1Edge d2' (f1 - 1) (1 ::ₘ b1) (3 ::ₘ (vp - 3 + 1) ::ₘ 2 ::ₘ c1.erase vp) 1 3 := by
            rw [show vp - 3 + 1 = 3 by omega]
            have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2') (w := 1) (v := 3) (M := 2)
              (br := b1) (cr := 3 ::ₘ 2 ::ₘ c1.erase vp) le_rfl (by decide) (by decide) le_rfl
              hb1_2
              (fun u hu => by
                rcases Multiset.mem_cons.mp hu with rfl | hu1; decide
                rcases Multiset.mem_cons.mp hu1 with rfl | hu2; decide
                exact hc1_2 u (hc1_eq ▸ Multiset.mem_cons_of_mem hu2))
              (by dsimp only [d2']; omega)
              (by dsimp only [d2']; simp only [Multiset.sum_cons]; clear * - hc1_er_s hbc1_diff hw_eq3 hv5 hvp5; omega) h2g
            rwa [show b1.card + (3 ::ₘ 2 ::ₘ c1.erase vp).card + 1 = f1 - 1 by
              simp only [Multiset.card_cons]; clear * - hc1_er_c hcard1 hf1; omega] at hr
          have hgl := h2_opWB_glue (d := d) (f1 := f2) (f2 := f1) (s := s) (x0 := 3) (y0 := vp)
            (w := 3) (v := 5) (w1 := 2) (w2 := 1) (v1 := 2) (v2 := 3) (d2 := d2')
            (b1 := b2.erase 3) (b2 := b1) (c1 := c2.erase 2) (c2 := 2 ::ₘ c1.erase vp)
            hf2 hf1 hs1 (by omega) le_rfl (by omega) (by simp)
            (by dsimp only [d2']; clear * - hbc1_diff h2b1 hc1_vp hvp5 hcard1 hw_eq3 hv5 hf1; omega)
            (by dsimp only [d2']; clear * - hb_sum hS_eq hw_eq3 hpqs hf1; omega)
            (by decide) le_rfl (by decide) (by decide) rfl rfl (by decide)
            (fun u hu => by have := hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (fun u hu => by have := hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (by dsimp only [d2']; clear * - hb_sum hb2_er_s hw_eq3; omega)
            (by dsimp only [d2']; clear * - hb_sum hc2_er_s heq_sum hw_eq3; omega)
            (by clear * - hb2_er_c hc2_er_c hcard2 hf2; omega) ht2
          refine h2_real_cast rfl (Multiset.cons_swap f2 f1 _) ?_ ?_ hgl
          · conv_rhs => rw [hw_eq3, hb2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
          · conv_rhs => rw [hv5, hc1_eq, hc2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
      by_cases h2_in_b2 : 2 ∈ b2
      · have hb2_eq := (Multiset.cons_erase h2_in_b2).symm
        have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
        have hb2_er_s : (b2.erase 2).sum + 2 = b2.sum := by
          have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
        have hc2_er_s : (c2.erase 2).sum + 2 = c2.sum := by
          have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
        have hb2_er_c : (b2.erase 2).card + 1 = b2.card := by
          have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
        have hc2_er_c : (c2.erase 2).card + 1 = c2.card := by
          have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
        have hb1_ne : b1 ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at hbc1_diff; clear * - hbc1_diff hw_eq3 hvp4 hvp_v; omega
        by_cases h3_in_b1 : 3 ∈ b1
        · set d2' := b1.sum + 3
          have h2g : 2 * ((2 ::ₘ b1) + (2 ::ₘ c1)).gcd ≤ 2 := by
            apply h2_two_mul_gcd_le_of_nondiv (M := 2) (y := 3) le_rfl
              (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 2 c1)))
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h3_in_b1))) (by decide)
          have ht2 : HasR1Edge d2' f1 (1 ::ₘ 2 ::ₘ b1) ((v - 2) ::ₘ 2 ::ₘ c1) 1 (v - 2) := by
            have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2') (w := 1) (v := v - 2) (M := 2)
              (br := 2 ::ₘ b1) (cr := 2 ::ₘ c1) le_rfl (by clear * - hvp4 hvp_v; omega)
              (by clear * - hvp4 hvp_v; omega) le_rfl
              (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb1_2 u hu')
              (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc1_2 u hu')
              (by simp only [Multiset.sum_cons, d2']; omega)
              (by simp only [Multiset.sum_cons, d2']; clear * - hbc1_diff hw_eq3 hvp4 hvp_v; omega) h2g
            rwa [show (2 ::ₘ b1).card + (2 ::ₘ c1).card + 1 = f1 by simp only [Multiset.card_cons]; omega] at hr
          have hgl := h2_direct_glue (d := d) (f1 := f2) (f2 := f1) (s := s) (w := 3) (v := v)
            (w1 := 2) (w2 := 1) (v1 := 2) (v2 := v - 2) (d2 := d2')
            (b1 := b2.erase 2) (b2 := 2 ::ₘ b1) (c1 := c2.erase 2) (c2 := 2 ::ₘ c1)
            hf2 hf1 hs1 (by omega)
            (by dsimp only [d2']; clear * - hbc1_diff h2b1 hc1_vp hvp4 hvp_v hcard1 hw_eq3; omega)
            (by dsimp only [d2']; clear * - hS_eq hb_sum hpqs hw_eq3; omega)
            (by omega) le_rfl (by omega) (by clear * - hvp4 hvp_v; omega)
            rfl (by clear * - hvp4 hvp_v; omega) (by decide)
            (fun u hu => by have := hb2_2 u (hb2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (fun u hu => by have := hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (by dsimp only [d2']; clear * - hb_sum hb2_er_s hw_eq3; omega)
            (by dsimp only [d2']; clear * - hc_sum hc2_er_s hbc1_diff hw_eq3 hvp4 hvp_v; omega)
            (by simp only [Multiset.card_cons]; omega) ht2
          refine h2_real_cast rfl (Multiset.cons_swap f2 f1 _) ?_ ?_ hgl
          · conv_rhs => rw [hw_eq3, hb2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
          · conv_rhs => rw [hc2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
        · have hb1_all2 : ∀ u ∈ b1, u = 2 := fun u hu => by
            have h1 := hb1_2 u hu; have h2 := hb1_3 u hu
            have h3 : u ≠ 3 := fun h => h3_in_b1 (h ▸ hu)
            omega
          have h2_in_b1 : 2 ∈ b1 := by
            rcases Multiset.exists_mem_of_ne_zero hb1_ne with ⟨u, hu⟩
            rwa [hb1_all2 u hu] at hu
          by_cases hv6 : 6 ≤ v
          · have hb1_eq := (Multiset.cons_erase h2_in_b1).symm
            have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
            have hb1_er_s : (b1.erase 2).sum + 2 = b1.sum := by
              have := congrArg Multiset.sum hb1_eq; simp only [Multiset.sum_cons] at this; omega
            have hc2_er_s : (c2.erase 2).sum + 2 = c2.sum := by
              have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
            have hb1_er_c : (b1.erase 2).card + 1 = b1.card := by
              have := congrArg Multiset.card hb1_eq; simp only [Multiset.card_cons] at this; omega
            have hc2_er_c : (c2.erase 2).card + 1 = c2.card := by
              have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
            have h2g : 2 * ((2 ::ₘ b2) + c2.erase 2).gcd ≤ 2 := by
              apply h2_two_mul_gcd_le_of_nondiv (M := 2) (y := 3) le_rfl
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 b2)))
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h3_in))) (by decide)
            set d2' := b2.sum + 3
            have ht2 : HasR1Edge d2' f2 (1 ::ₘ 2 ::ₘ b2) (5 ::ₘ c2.erase 2) 1 5 := by
              have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2') (w := 1) (v := 5) (M := 2)
                (br := 2 ::ₘ b2) (cr := c2.erase 2) le_rfl (by decide) (by decide) le_rfl
                (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
                (fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu))
                (by simp only [Multiset.sum_cons, d2']; omega)
                (by dsimp only [d2']; clear * - hc2_er_s heq_sum; omega) h2g
              rwa [show (2 ::ₘ b2).card + (c2.erase 2).card + 1 = f2 by
                simp only [Multiset.card_cons]; omega] at hr
            have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := 3) (v := v)
              (w1 := 2) (w2 := 1) (v1 := v - 5) (v2 := 5) (d2 := d2')
              (b1 := b1.erase 2) (b2 := 2 ::ₘ b2) (c1 := 2 ::ₘ c1) (c2 := c2.erase 2)
              hf1 hf2 hs1 hpqs (by dsimp only [d2']; omega)
              (by dsimp only [d2']; clear * - hb_sum hbc1_diff h2b1 hc1_vp hvp4 hcard1 hpqs hw_eq3 hv6; omega)
              (by omega) le_rfl (by omega) (by omega)
              rfl (by omega) (by omega)
              (fun u hu => by have := hb1_2 u (hb1_eq ▸ Multiset.mem_cons_of_mem hu); omega)
              (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; have := hc1_2 u hu'; omega)
              (by dsimp only [d2']; clear * - hb_sum hb1_er_s hw_eq3; omega)
              (by simp only [Multiset.sum_cons, d2']; clear * - hc_sum hc2_er_s heq_sum hv6; omega)
              (by simp only [Multiset.card_cons]; omega) ht2
            refine h2_real_cast rfl rfl ?_ ?_ hgl
            · conv_rhs => rw [hw_eq3, hb1_eq]
              simp only [← Multiset.singleton_add]; ac_rfl
            · conv_rhs => rw [hc2_eq]
              simp only [← Multiset.singleton_add]; ac_rfl
          · exact hv45_solve h2_in_b1 (by clear * - hvp4 hvp_v hv6; omega)
      · have hb2_all3 : ∀ u ∈ b2, u = 3 := fun u hu => by
          have h1 := hb2_2 u hu; have h2 := hb2_3 u hu
          have h3 : u ≠ 2 := fun h => h2_in_b2 (h ▸ hu)
          omega
        have h2_in_b1 : 2 ∈ b1 := by
          rcases hb_nc with ⟨u, hu, t, ht, hut⟩
          have ht3 : t ≤ 3 := by
            rcases Multiset.mem_cons.mp ht with rfl | ht'
            · omega
            · rcases Multiset.mem_add.mp ht' with h1 | h2
              · exact hb1_3 t h1
              · exact hb2_3 t h2
          rcases Multiset.mem_cons.mp hu with rfl | hu'
          · omega
          · rcases Multiset.mem_add.mp hu' with h1 | h2
            · have := hb1_2 u h1; have hu2 : u = 2 := by omega
              rwa [hu2] at h1
            · have := hb2_all3 u h2; omega
        by_cases hv6 : 6 ≤ v
        · have hb1_eq := (Multiset.cons_erase h2_in_b1).symm
          have hc2_eq := (Multiset.cons_erase h2_in_c2).symm
          have hb1_er_s : (b1.erase 2).sum + 2 = b1.sum := by
            have := congrArg Multiset.sum hb1_eq; simp only [Multiset.sum_cons] at this; omega
          have hc2_er_s : (c2.erase 2).sum + 2 = c2.sum := by
            have := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at this; omega
          have hb1_er_c : (b1.erase 2).card + 1 = b1.card := by
            have := congrArg Multiset.card hb1_eq; simp only [Multiset.card_cons] at this; omega
          have hc2_er_c : (c2.erase 2).card + 1 = c2.card := by
            have := congrArg Multiset.card hc2_eq; simp only [Multiset.card_cons] at this; omega
          have h2g : 2 * ((2 ::ₘ b2) + c2.erase 2).gcd ≤ 2 := by
            apply h2_two_mul_gcd_le_of_nondiv (M := 2) (y := 3) le_rfl
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 b2)))
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h3_in))) (by decide)
          set d2' := b2.sum + 3
          have ht2 : HasR1Edge d2' f2 (1 ::ₘ 2 ::ₘ b2) (5 ::ₘ c2.erase 2) 1 5 := by
            have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2') (w := 1) (v := 5) (M := 2)
              (br := 2 ::ₘ b2) (cr := c2.erase 2) le_rfl (by decide) (by decide) le_rfl
              (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
              (fun u hu => hc2_2 u (hc2_eq ▸ Multiset.mem_cons_of_mem hu))
              (by simp only [Multiset.sum_cons, d2']; omega)
              (by dsimp only [d2']; clear * - hc2_er_s heq_sum; omega) h2g
            rwa [show (2 ::ₘ b2).card + (c2.erase 2).card + 1 = f2 by
              simp only [Multiset.card_cons]; omega] at hr
          have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := 3) (v := v)
            (w1 := 2) (w2 := 1) (v1 := v - 5) (v2 := 5) (d2 := d2')
            (b1 := b1.erase 2) (b2 := 2 ::ₘ b2) (c1 := 2 ::ₘ c1) (c2 := c2.erase 2)
            hf1 hf2 hs1 hpqs (by dsimp only [d2']; omega)
            (by dsimp only [d2']; clear * - hb_sum hbc1_diff h2b1 hc1_vp hvp4 hcard1 hpqs hw_eq3 hv6; omega)
            (by omega) le_rfl (by omega) (by omega)
            rfl (by omega) (by omega)
            (fun u hu => by have := hb1_2 u (hb1_eq ▸ Multiset.mem_cons_of_mem hu); omega)
            (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; have := hc1_2 u hu'; omega)
            (by dsimp only [d2']; clear * - hb_sum hb1_er_s hw_eq3; omega)
            (by simp only [Multiset.sum_cons, d2']; clear * - hc_sum hc2_er_s heq_sum hv6; omega)
            (by simp only [Multiset.card_cons]; omega) ht2
          refine h2_real_cast rfl rfl ?_ ?_ hgl
          · conv_rhs => rw [hw_eq3, hb1_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
          · conv_rhs => rw [hc2_eq]
            simp only [← Multiset.singleton_add]; ac_rfl
        · exact hv45_solve h2_in_b1 (by clear * - hvp4 hvp_v hv6; omega)

/-- Universal equal-sum solver for Piece C2: given ANY `b1, b2, c1, c2` with `b2.sum = c2.sum`,
    `b2.card + c2.card = f2 - 1`, `b1.card + c1.card = f1 - 3`, `wp ∈ b2`, solves unconditionally! -/
private lemma h2_c2_eq_universal {d f1 f2 s wp vp w v : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp)
    (hwp_s : wp - 3 ≤ s)
    (hb_nc : ∃ u ∈ (w ::ₘ (b1 + b2)), ∃ t ∈ (w ::ₘ (b1 + b2)), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (c1 + c2)), ∃ t ∈ (v ::ₘ (c1 + c2)), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (b1 + b2)), ∃ t ∈ (w ::ₘ (b1 + b2)), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (c1 + c2)), ∃ t ∈ (v ::ₘ (c1 + c2)), u + 2 ≤ t))
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hb1_wp : ∀ u ∈ b1, u ≤ wp) (hb2_wp : ∀ u ∈ b2, u ≤ wp)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hc1_vp : ∀ u ∈ c1, u ≤ vp) (hc2_vp : ∀ u ∈ c2, u ≤ vp)
    (hwp_in : wp ∈ b2) (hvp_in : vp ∈ c1 + c2)
    (hb_c3 : 3 ≤ (w ::ₘ (b1 + b2)).card)
    (hcard2 : b2.card + c2.card = f2 - 1) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq_sum : b2.sum = c2.sum)
    (hb_sum : b1.sum + b2.sum + w = d) (hc_sum : c1.sum + c2.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hb2_ge : wp ≤ b2.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hwp_in); simp only [Multiset.sum_cons] at this; omega
  have hc2_ne : c2 ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at heq_sum; omega
  have hw3 : 3 ≤ w := by omega
  have hv3 : 3 ≤ v := by omega
  have hwp_s_lt : wp - 3 < s := by
    have hb12_s : 2 * (b1.card + b2.card) + (wp - 2) ≤ b1.sum + b2.sum := by
      have h1 := (Multiset.cons_erase hwp_in).symm
      have h2 := h2_ms_ge_sum (m := b1 + b2.erase wp) (k := 2) (fun u hu => by
        rcases Multiset.mem_add.mp hu with ha | hb
        · exact hb1_2 u ha
        · exact hb2_2 u (h1 ▸ Multiset.mem_cons_of_mem hb))
      have hc' := congrArg Multiset.card h1
      have hs' := congrArg Multiset.sum h1
      simp only [Multiset.card_add, Multiset.sum_add, Multiset.card_cons, Multiset.sum_cons] at h2 hc' hs'
      clear * - h2 hc' hs' hwp3; omega
    have hc12_s : 2 * (c1.card + c2.card) + (vp - 2) ≤ c1.sum + c2.sum := by
      have h1 := (Multiset.cons_erase hvp_in).symm
      have h2 := h2_ms_ge_sum (m := (c1 + c2).erase vp) (k := 2) (fun u hu => by
        rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hu) with ha | hb
        · exact hc1_2 u ha
        · exact hc2_2 u hb)
      have hc' := congrArg Multiset.card h1
      have hs' := congrArg Multiset.sum h1
      simp only [Multiset.card_add, Multiset.sum_add, Multiset.card_cons, Multiset.sum_cons] at hc' hs'
      clear * - h2 hc' hs' hwp3 hwp_lt_vp; omega
    clear * - hb12_s hc12_s hb_sum hc_sum hpqs hcard1 hcard2 hwp3 hwp_w hvp_v hwp_lt_vp hf1 hf2 hs1; omega
  by_cases hgt : ∃ z ∈ c2, wp < z
  · rcases hgt with ⟨z, hz, hlt⟩
    exact h2_eq_bridge_opWB hf1 hf2 hs1 hpqs hw3 hv3 hwp3 hlt hwp_s
      hb1_2 hb2_2 hc1_2 hc2_2 hwp_in hz hcard2 hcard1 heq_sum hb_sum hc_sum
  · push Not at hgt
    by_cases hlt3 : ∃ z ∈ c2, z + 3 ≤ wp
    · rcases hlt3 with ⟨z, hz, h3⟩
      exact h2_eq_bridge_opWW hf1 hf2 hs1 hpqs hw3 hv3 (hc2_2 z hz) h3 (by omega)
        hb1_2 hb2_2 hc1_2 hc2_2 hwp_in hz hcard2 hcard1 heq_sum hb_sum hc_sum
    · push Not at hlt3
      by_cases h1 : ∃ z ∈ c2, z + 1 = wp
      · rcases h1 with ⟨z, hz, hzeq⟩
        by_cases hwp4 : 4 ≤ wp
        · exact h2_eq_bridge_opWB_swap hf1 hf2 hs1 hpqs hw3 hv3 (by omega) (by omega) (by omega)
            hb1_2 hb2_2 hc1_2 hc2_2 hwp_in hz hcard2 hcard1 heq_sum hb_sum hc_sum
        · have hwp_eq3 : wp = 3 := by omega
          by_cases hall2 : ∀ u ∈ c2, u = 2
          · exact h2_c2_eq_wp3_all2 hf1 hf2 hs1 hpqs hw3 (by omega) hvp_v hb_nc
              hb1_2 hb2_2 (fun u hu => by have := hb1_wp u hu; omega) (fun u hu => by have := hb2_wp u hu; omega)
              hc1_2 hall2 (hwp_eq3 ▸ hwp_in) hvp_in hcard2 hcard1 heq_sum hb_sum hc_sum
          · push Not at hall2
            rcases hall2 with ⟨u, hu, hu2⟩
            have hu_eq3 : u = 3 := by have := hc2_2 u hu; have := hgt u hu; omega
            have h3_in_c2 : 3 ∈ c2 := hu_eq3 ▸ hu
            have hwp_in_b : wp ∈ w ::ₘ (b1 + b2) :=
              Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hwp_in))
            have hwp_in_c : wp ∈ v ::ₘ (c1 + c2) :=
              Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (hwp_eq3 ▸ h3_in_c2)))
            have h2_in_c2 : 2 ∈ c2 := by rw [show z = 2 by omega] at hz; exact hz
            have h2_in_cer : 2 ∈ (v ::ₘ (c1 + c2)).erase wp := by
              rw [Multiset.mem_erase_of_ne (by omega)]
              exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h2_in_c2))
            have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase wp := by
              rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
            have hcer_nc : ∃ a ∈ (v ::ₘ (c1 + c2)).erase wp, ∃ b ∈ (v ::ₘ (c1 + c2)).erase wp, a < b :=
              ⟨2, h2_in_cer, v, hv_in_cer, by omega⟩
            have hcer_sp2 : ∃ a ∈ (v ::ₘ (c1 + c2)).erase wp, ∃ b ∈ (v ::ₘ (c1 + c2)).erase wp, a + 2 ≤ b :=
              ⟨2, h2_in_cer, v, hv_in_cer, by omega⟩
            have hb_er_eq : (w ::ₘ (b1 + b2)).erase wp = w ::ₘ (b1 + b2.erase wp) := by
              have h1' : w ::ₘ (b1 + b2) = wp ::ₘ w ::ₘ (b1 + b2.erase wp) := by
                conv_lhs => rw [(Multiset.cons_erase hwp_in).symm, Multiset.add_cons, Multiset.cons_swap]
              rw [h1', Multiset.erase_cons_head]
            have hbr_ne : b1 + b2.erase wp ≠ 0 := by
              intro h0
              have hc' := congrArg Multiset.card h0
              have hc2' := congrArg Multiset.card (Multiset.cons_erase hwp_in)
              simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at hc' hc2'
              have hb2_c1 : b2.card = 1 := by omega
              have hb1_c0 : b1.card = 0 := by omega
              have hb2_eq_s : b2 = {wp} := by
                have := (Multiset.cons_erase hwp_in).symm
                have h0' : b2.erase wp = 0 := by
                  have h1'' : (b2.erase wp).card = 0 := by omega
                  exact Multiset.card_eq_zero.mp h1''
                rw [h0'] at this; exact this
              have hb2_s : b2.sum = 3 := by rw [hb2_eq_s, Multiset.sum_singleton, hwp_eq3]
              have hc2_ge5 : 5 ≤ c2.sum := by
                have h1'' := (Multiset.cons_erase h3_in_c2).symm
                have h2'' : 2 ∈ c2.erase 3 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_in_c2
                have h3'' := (Multiset.cons_erase h2'').symm
                have hs1' := congrArg Multiset.sum h1''
                have hs2' := congrArg Multiset.sum h3''
                simp only [Multiset.sum_cons] at hs1' hs2'; omega
              omega
            have hblt : ∃ u ∈ wp ::ₘ (b1 + b2.erase wp), u < w := by
              rcases hb_nc with ⟨a, ha, t, ht, hat⟩
              have ht_le : t ≤ w := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'
                · exact le_rfl
                · rcases Multiset.mem_add.mp ht' with h1' | h2'
                  · exact le_trans (hb1_wp t h1') hwp_w
                  · exact le_trans (hb2_wp t h2') hwp_w
              rcases Multiset.mem_cons.mp ha with rfl | ha'
              · omega
              · have hm : a ∈ wp ::ₘ (b1 + b2.erase wp) := by
                  rw [← Multiset.add_cons, Multiset.cons_erase hwp_in]; exact ha'
                exact ⟨a, hm, lt_of_lt_of_le hat ht_le⟩
            have hber := h2_erase_wp_spread hbr_ne
              (fun u hu => by
                rcases Multiset.mem_add.mp hu with h1' | h2'
                · exact hb1_wp u h1'
                · exact hb2_wp u ((Multiset.cons_erase hwp_in) ▸ Multiset.mem_cons_of_mem h2'))
              hwp_w hblt
            have hber_nc : ∃ a ∈ (w ::ₘ (b1 + b2)).erase wp, ∃ b ∈ (w ::ₘ (b1 + b2)).erase wp, a < b := by
              rw [hb_er_eq]; exact hber.1
            have hsol := h2_c1_solve_opWB_eq (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (x0 := wp)
              (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
              (by omega) (by omega) hs1 (by omega)
              (fun u hu => by
                rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
                rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
              (fun u hu => by
                rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
                rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
              (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_sum; omega)
              (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_sum; omega)
              (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
              hwp3 hwp_s_lt hwp_in_b hwp_in_c hber_nc hcer_nc (Or.inr hcer_sp2)
            by_cases hle : f1 ≤ f2
            · rw [max_eq_right hle, min_eq_left hle] at hsol
              exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
            · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol
      · push Not at h1
        by_cases hwp_in_c2 : wp ∈ c2
        · have hwp_in_b : wp ∈ w ::ₘ (b1 + b2) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hwp_in))
          have hwp_in_c : wp ∈ v ::ₘ (c1 + c2) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hwp_in_c2))
          have hb_er_eq : (w ::ₘ (b1 + b2)).erase wp = w ::ₘ (b1 + b2.erase wp) := by
            have h1' : w ::ₘ (b1 + b2) = wp ::ₘ w ::ₘ (b1 + b2.erase wp) := by
              conv_lhs => rw [(Multiset.cons_erase hwp_in).symm, Multiset.add_cons, Multiset.cons_swap]
            rw [h1', Multiset.erase_cons_head]
          have hbr_ne : b1 + b2.erase wp ≠ 0 := by
            intro h0
            have hc' := congrArg Multiset.card h0
            have hc2' := congrArg Multiset.card (Multiset.cons_erase hwp_in)
            simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at hc' hc2'
            have hb2_eq_s : b2 = {wp} := by
              have := (Multiset.cons_erase hwp_in).symm
              rw [Multiset.card_eq_zero.mp (by omega : (b2.erase wp).card = 0)] at this; exact this
            have hc2_eq_s : c2 = {wp} := by
              have h1' := (Multiset.cons_erase hwp_in_c2).symm
              have hs' := congrArg Multiset.sum h1'
              simp only [Multiset.sum_cons] at hs'
              have hb2_s : b2.sum = wp := by rw [hb2_eq_s, Multiset.sum_singleton]
              have h0' : (c2.erase wp).sum = 0 := by omega
              have hc0' : (c2.erase wp).card = 0 := by
                have := h2_ms_ge_sum (m := c2.erase wp) (k := 2)
                  (fun x hx => hc2_2 x (h1' ▸ Multiset.mem_cons_of_mem hx)); omega
              rw [Multiset.card_eq_zero.mp hc0'] at h1'; exact h1'
            have : b2.card + c2.card = 2 := by rw [hb2_eq_s, hc2_eq_s]; simp
            omega
          have hblt : ∃ u ∈ wp ::ₘ (b1 + b2.erase wp), u < w := by
            rcases hb_nc with ⟨a, ha, t, ht, hat⟩
            have ht_le : t ≤ w := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'
              · exact le_rfl
              · rcases Multiset.mem_add.mp ht' with h1' | h2'
                · exact le_trans (hb1_wp t h1') hwp_w
                · exact le_trans (hb2_wp t h2') hwp_w
            rcases Multiset.mem_cons.mp ha with rfl | ha'
            · omega
            · have hm : a ∈ wp ::ₘ (b1 + b2.erase wp) := by
                rw [← Multiset.add_cons, Multiset.cons_erase hwp_in]; exact ha'
              exact ⟨a, hm, lt_of_lt_of_le hat ht_le⟩
          have hber := h2_erase_wp_spread hbr_ne
            (fun u hu => by
              rcases Multiset.mem_add.mp hu with h1' | h2'
              · exact hb1_wp u h1'
              · exact hb2_wp u ((Multiset.cons_erase hwp_in) ▸ Multiset.mem_cons_of_mem h2'))
            hwp_w hblt
          have hber_nc : ∃ a ∈ (w ::ₘ (b1 + b2)).erase wp, ∃ b ∈ (w ::ₘ (b1 + b2)).erase wp, a < b := by
            rw [hb_er_eq]; exact hber.1
          -- Check if c2.erase wp is non-empty!
          have hc2_er_ne : c2.erase wp ≠ 0 := by
            intro h0
            have hc2_eq_s : c2 = {wp} := by
              have := (Multiset.cons_erase hwp_in_c2).symm; rw [h0] at this; exact this
            have hb2_eq_s : b2 = {wp} := by
              have h1' := (Multiset.cons_erase hwp_in).symm
              have hs' := congrArg Multiset.sum h1'
              simp only [Multiset.sum_cons] at hs'
              have hc2_s : c2.sum = wp := by rw [hc2_eq_s, Multiset.sum_singleton]
              have hc0' : (b2.erase wp).card = 0 := by
                have := h2_ms_ge_sum (m := b2.erase wp) (k := 2)
                  (fun x hx => hb2_2 x (h1' ▸ Multiset.mem_cons_of_mem hx)); omega
              rw [Multiset.card_eq_zero.mp hc0'] at h1'; exact h1'
            have : b2.card + c2.card = 2 := by rw [hb2_eq_s, hc2_eq_s]; simp
            omega
          rcases Multiset.exists_mem_of_ne_zero hc2_er_ne with ⟨u0, hu0⟩
          have hu0_in_c2 : u0 ∈ c2 := (Multiset.cons_erase hwp_in_c2) ▸ Multiset.mem_cons_of_mem hu0
          have hu0_le_wp : u0 ≤ wp := hgt u0 hu0_in_c2
          have hu0_in_cer : u0 ∈ (v ::ₘ (c1 + c2)).erase wp := by
            have h1' : v ::ₘ (c1 + c2) = wp ::ₘ v ::ₘ (c1 + c2.erase wp) := by
              conv_lhs => rw [(Multiset.cons_erase hwp_in_c2).symm, Multiset.add_cons, Multiset.cons_swap]
            rw [h1', Multiset.erase_cons_head]
            exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hu0))
          have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase wp := by
            rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
          have hcer_nc : ∃ a ∈ (v ::ₘ (c1 + c2)).erase wp, ∃ b ∈ (v ::ₘ (c1 + c2)).erase wp, a < b :=
            ⟨u0, hu0_in_cer, v, hv_in_cer, by omega⟩
          have hsp2_er : (∃ a ∈ (w ::ₘ (b1 + b2)).erase wp, ∃ b ∈ (w ::ₘ (b1 + b2)).erase wp, a + 2 ≤ b) ∨
              (∃ a ∈ (v ::ₘ (c1 + c2)).erase wp, ∃ b ∈ (v ::ₘ (c1 + c2)).erase wp, a + 2 ≤ b) := by
            rcases hsp2 with hb_sp | hc_sp
            · left; rw [hb_er_eq]
              have h1' : w ::ₘ (b1 + b2) = w ::ₘ wp ::ₘ (b1 + b2.erase wp) := by
                conv_lhs => rw [(Multiset.cons_erase hwp_in).symm, Multiset.add_cons]
              rw [h1'] at hb_sp; exact hber.2 hb_sp
            · right
              rcases hc_sp with ⟨a, ha, t, ht, hat⟩
              have ht_le : t ≤ v := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'
                · exact le_rfl
                · rcases Multiset.mem_add.mp ht' with h1' | h2'
                  · exact le_trans (hc1_vp t h1') hvp_v
                  · exact le_trans (hc2_vp t h2') hvp_v
              by_cases hawp : a = wp
              · exact ⟨u0, hu0_in_cer, v, hv_in_cer, by omega⟩
              · have ha_in : a ∈ (v ::ₘ (c1 + c2)).erase wp := (Multiset.mem_erase_of_ne hawp).mpr ha
                exact ⟨a, ha_in, v, hv_in_cer, by omega⟩
          have hsol := h2_c1_solve_opWB_eq (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (x0 := wp)
            (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
            (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs; omega)
            (fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
              rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
            (fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
              rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
            (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_sum; omega)
            (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_sum; omega)
            (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
            hwp3 hwp_s_lt hwp_in_b hwp_in_c hber_nc hcer_nc hsp2_er
          by_cases hle : f1 ≤ f2
          · rw [max_eq_right hle, min_eq_left hle] at hsol
            exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
          · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol
        · -- Every element u ∈ c2 satisfies u + 2 = wp (so wp ≥ 4 and c2.card ≥ 2)!
          have hc2_all : ∀ u ∈ c2, u + 2 = wp := fun u hu => by
            have h1' := hgt u hu; have h2' := hlt3 u hu; have h3' := h1 u hu
            have h4' : u ≠ wp := fun h => hwp_in_c2 (h ▸ hu)
            omega
          rcases Multiset.exists_mem_of_ne_zero hc2_ne with ⟨z0, hz0⟩
          have hz0_eq : z0 + 2 = wp := hc2_all z0 hz0
          have hz0_2 : 2 ≤ z0 := hc2_2 z0 hz0
          have hc2_er_ne : c2.erase z0 ≠ 0 := by
            intro h0
            have hc2_s : c2.sum = z0 := by
              have h1' := (Multiset.cons_erase hz0).symm; rw [h0] at h1'; rw [h1']; simp
            omega
          have hz0_in_c2er : z0 ∈ c2.erase z0 := by
            rcases Multiset.exists_mem_of_ne_zero hc2_er_ne with ⟨u, hu⟩
            have hu_eq : u = z0 := by
              have := hc2_all u ((Multiset.cons_erase hz0) ▸ Multiset.mem_cons_of_mem hu); omega
            rwa [hu_eq] at hu
          have hwp_in_b : wp ∈ w ::ₘ (b1 + b2) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hwp_in))
          have hz0_in_c : z0 ∈ v ::ₘ (c1 + c2) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz0))
          have hb_er_eq : (w ::ₘ (b1 + b2)).erase wp = w ::ₘ (b1 + b2.erase wp) := by
            have h1' : w ::ₘ (b1 + b2) = wp ::ₘ w ::ₘ (b1 + b2.erase wp) := by
              conv_lhs => rw [(Multiset.cons_erase hwp_in).symm, Multiset.add_cons, Multiset.cons_swap]
            rw [h1', Multiset.erase_cons_head]
          have hbr_ne : b1 + b2.erase wp ≠ 0 := by
            intro h0
            have hc' := congrArg Multiset.card h0
            have hc2' := congrArg Multiset.card (Multiset.cons_erase hwp_in)
            simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at hc' hc2' hb_c3
            omega
          have hblt : ∃ u ∈ wp ::ₘ (b1 + b2.erase wp), u < w := by
            rcases hb_nc with ⟨a, ha, t, ht, hat⟩
            have ht_le : t ≤ w := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'
              · exact le_rfl
              · rcases Multiset.mem_add.mp ht' with h1' | h2'
                · exact le_trans (hb1_wp t h1') hwp_w
                · exact le_trans (hb2_wp t h2') hwp_w
            rcases Multiset.mem_cons.mp ha with rfl | ha'
            · omega
            · have hm : a ∈ wp ::ₘ (b1 + b2.erase wp) := by
                rw [← Multiset.add_cons, Multiset.cons_erase hwp_in]; exact ha'
              exact ⟨a, hm, lt_of_lt_of_le hat ht_le⟩
          have hber := h2_erase_wp_spread hbr_ne
            (fun u hu => by
              rcases Multiset.mem_add.mp hu with h1' | h2'
              · exact hb1_wp u h1'
              · exact hb2_wp u ((Multiset.cons_erase hwp_in) ▸ Multiset.mem_cons_of_mem h2'))
            hwp_w hblt
          have hber_nc : ∃ a ∈ (w ::ₘ (b1 + b2)).erase wp, ∃ b ∈ (w ::ₘ (b1 + b2)).erase wp, a < b := by
            rw [hb_er_eq]; exact hber.1
          have hz0_in_cer : z0 ∈ (v ::ₘ (c1 + c2)).erase z0 := by
            have h1' : v ::ₘ (c1 + c2) = z0 ::ₘ v ::ₘ (c1 + c2.erase z0) := by
              conv_lhs => rw [(Multiset.cons_erase hz0).symm, Multiset.add_cons, Multiset.cons_swap]
            rw [h1', Multiset.erase_cons_head]
            exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz0_in_c2er))
          have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase z0 := by
            rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
          have hcer_nc : ∃ a ∈ (v ::ₘ (c1 + c2)).erase z0, ∃ b ∈ (v ::ₘ (c1 + c2)).erase z0, a < b :=
            ⟨z0, hz0_in_cer, v, hv_in_cer, by omega⟩
          have hcer_sp2 : ∃ a ∈ (v ::ₘ (c1 + c2)).erase z0, ∃ b ∈ (v ::ₘ (c1 + c2)).erase z0, a + 2 ≤ b :=
            ⟨z0, hz0_in_cer, v, hv_in_cer, by omega⟩
          have hsol := h2_c1_solve_opWW_diff2 (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (y0 := z0)
            (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
            (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs; omega)
            (fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
              rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
            (fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
              rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
            (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_sum; omega)
            (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_sum; omega)
            (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
            hz0_2 (by clear * - hwp_s_lt hz0_eq; omega) (hz0_eq.symm ▸ hwp_in_b) hz0_in_c
            (hz0_eq.symm ▸ hber_nc) hcer_nc (Or.inr hcer_sp2)
          by_cases hle : f1 ≤ f2
          · rw [max_eq_right hle, min_eq_left hle] at hsol
            exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
          · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol

/-- Solves ANY `FIXED_EQ` obstruction from `h2_c2_gc_nondeg` or `h2_const_overlap_my`
    (handling both `wp ∈ b2_f` via `h2_c2_eq_universal` and `kb = 0, wp ∉ b2_f` via `y ∈ bf`). -/
private lemma h2_c2_fixed_eq_solve {d f1 f2 s M y wp vp w v kb kc : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (_hsc : Lc.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwp_s : wp - 3 ≤ s)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_c3 : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc_c3 : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = f1 + f2 - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp))
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hkkc : kb + kc = f2 - 3)
    (hmn_eq_mx : minSum Lb kb = maxSum Lb kb)
    (heq : bf.sum + minSum Lb kb = cf.sum + minSum Lc kc) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  rcases h2_minSum_split Lb hkb_le with ⟨b1, b2_l, hspb, hb2c, hb2s⟩
  rcases h2_minSum_split Lc hkc_le with ⟨c1, c2_l, hspc, hc2c, hc2s⟩
  set b2 := bf + b2_l
  set c2 := cf + c2_l
  have hb_tot : bf + (Lb : Multiset ℕ) = b1 + b2 := by rw [hspb]; dsimp only [b2]; ac_rfl
  have hc_tot : cf + (Lc : Multiset ℕ) = c1 + c2 := by rw [hspc]; dsimp only [c2]; ac_rfl
  have hb1_2 : ∀ u ∈ b1, 2 ≤ u := fun u hu => le_trans hM2 (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
  have hb2_2 : ∀ u ∈ b2, 2 ≤ u := fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2
    · exact le_trans hM2 (hbf_M u h1)
    · exact le_trans hM2 (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr h2)))).1
  have hb1_wp : ∀ u ∈ b1, u ≤ wp := fun u hu => (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hu)))).2
  have hb2_wp : ∀ u ∈ b2, u ≤ wp := fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2
    · exact hbf_wp u h1
    · exact (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr h2)))).2
  have hc1_2 : ∀ u ∈ c1, 2 ≤ u := fun u hu => le_trans hM2 (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
  have hc2_2 : ∀ u ∈ c2, 2 ≤ u := fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2
    · exact le_trans hM2 (hcf_M u h1)
    · exact le_trans hM2 (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr h2)))).1
  have hc1_vp : ∀ u ∈ c1, u ≤ vp := fun u hu => (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).2
  have hc2_vp : ∀ u ∈ c2, u ≤ vp := fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2
    · exact hcf_vp u h1
    · exact (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr h2)))).2
  have hb_s_eq : b1.sum + b2.sum + w = d := by
    have := congrArg Multiset.sum hb_tot; simp only [Multiset.sum_add, Multiset.sum_coe] at this; omega
  have hc_s_eq : c1.sum + c2.sum + v = d := by
    have := congrArg Multiset.sum hc_tot; simp only [Multiset.sum_add, Multiset.sum_coe] at this; omega
  have hcard2 : b2.card + c2.card = f2 - 1 := by simp only [b2, c2, Multiset.card_add]; omega
  have hcard1 : b1.card + c1.card = f1 - 3 := by
    have h1 := congrArg Multiset.card hspb; have h2 := congrArg Multiset.card hspc
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; omega
  have heq_sum : b2.sum = c2.sum := by simp only [b2, c2, Multiset.sum_add]; omega
  by_cases hwp_in : wp ∈ b2
  · rw [hb_tot] at hb_c3 hb_nc hsp2 ⊢
    rw [hc_tot] at hvp_in_c hc_nc hsp2 ⊢
    exact h2_c2_eq_universal hf1 hf2 hs1 hpqs hwp3 hwp_w hvp_v hwp_lt_vp hwp_s
      hb_nc hc_nc hsp2 hb1_2 hb2_2 hb1_wp hb2_wp hc1_2 hc2_2 hc1_vp hc2_vp
      hwp_in hvp_in_c hb_c3 hcard2 hcard1 heq_sum hb_s_eq hc_s_eq
  · have hkb0 : kb = 0 := by
      by_contra hpos
      by_cases hfull : kb = Lb.length
      · have hb1_0 : b1 = 0 := Multiset.card_eq_zero.mp (by
          have := congrArg Multiset.card hspb; simp only [Multiset.coe_card, Multiset.card_add] at this; omega)
        rw [hb_tot, hb1_0, zero_add] at hwp_in_b
        exact hwp_in hwp_in_b
      · have hLb_ne : Lb ≠ [] := by intro h; rw [h] at hkb_le; simp at hkb_le; omega
        have hLb_const : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) =
            Lb[Lb.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLb_ne) one_pos) := by
          by_contra hne
          have hlt : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) <
              Lb[Lb.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLb_ne) one_pos) := by
            have := list_getElem_mono_of_pairwise hsb (Nat.zero_le (Lb.length - 1))
              (Nat.sub_lt (List.length_pos_of_ne_nil hLb_ne) one_pos)
            omega
          have hmn_lt : minSum Lb kb < maxSum Lb kb :=
            h2_minSum_lt_maxSum_of_nonconst hsb (by omega) (by omega) hlt
          omega
        rcases h2_sorted_const_eq hsb hLb_ne hLb_const with ⟨hall_c, _⟩
        have hwp_in_Lb : wp ∈ (Lb : Multiset ℕ) := by
          rcases Multiset.mem_add.mp hwp_in_b with h1 | h2
          · exact absurd (Multiset.mem_add.mpr (Or.inl h1)) hwp_in
          · exact h2
        have hwp_eq_c : wp = Lb[0]'(List.length_pos_of_ne_nil hLb_ne) :=
          hall_c wp (Multiset.mem_coe.mp hwp_in_Lb)
        have hb2l_ne : b2_l ≠ 0 := by intro h; rw [h, Multiset.card_zero] at hb2c; omega
        rcases Multiset.exists_mem_of_ne_zero hb2l_ne with ⟨u0, hu0⟩
        have hu0_eq : u0 = wp := by
          rw [hwp_eq_c]
          exact hall_c u0 (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hu0)))
        exact hwp_in (Multiset.mem_add.mpr (Or.inr (hu0_eq ▸ hu0)))
    have hb2l_0 : b2_l = 0 := Multiset.card_eq_zero.mp (by omega)
    have hb2_eq_bf : b2 = bf := by simp [b2, hb2l_0]
    have hw3 : 3 ≤ w := by omega
    have hv3 : 3 ≤ v := by omega
    rcases hcases with ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, _⟩ | ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, _⟩
    · -- bf = {M, y}, cf = 0, b2 = {M, y}!
      have hy_in_b2 : y ∈ b2 := by rw [hb2_eq_bf, hbf]; simp
      have hM_in_b2 : M ∈ b2 := by rw [hb2_eq_bf, hbf]; simp
      have hb2_s : b2.sum = M + y := by rw [hb2_eq_bf, hbf]; simp
      have hc2_ne : c2 ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at heq_sum; omega
      by_cases hgt : ∃ z ∈ c2, y < z
      · rcases hgt with ⟨z, hz, hlt⟩
        rw [hb_tot, hc_tot]
        exact h2_eq_bridge_opWB hf1 hf2 hs1 hpqs hw3 hv3 (by omega) hlt (by omega)
          hb1_2 hb2_2 hc1_2 hc2_2 hy_in_b2 hz hcard2 hcard1 heq_sum hb_s_eq hc_s_eq
      · push Not at hgt
        by_cases hlt3 : ∃ z ∈ c2, z + 3 ≤ y
        · rcases hlt3 with ⟨z, hz, h3⟩
          rw [hb_tot, hc_tot]
          exact h2_eq_bridge_opWW hf1 hf2 hs1 hpqs hw3 hv3 (hc2_2 z hz) h3 (by omega)
            hb1_2 hb2_2 hc1_2 hc2_2 hy_in_b2 hz hcard2 hcard1 heq_sum hb_s_eq hc_s_eq
        · push Not at hlt3
          by_cases h1 : ∃ z ∈ c2, z + 1 = y
          · rcases h1 with ⟨z, hz, hzeq⟩
            by_cases hy4 : 4 ≤ y
            · rw [hb_tot, hc_tot]
              exact h2_eq_bridge_opWB_swap hf1 hf2 hs1 hpqs hw3 hv3 (by omega) (by omega) (by omega)
                hb1_2 hb2_2 hc1_2 hc2_2 hy_in_b2 hz hcard2 hcard1 heq_sum hb_s_eq hc_s_eq
            · have hy_eq3 : y = 3 := by omega
              have hM_eq2 : M = 2 := by omega
              by_cases h3c : 3 ∈ c2
              · have h2c : 2 ∈ c2 := by rw [show z = 2 by omega] at hz; exact hz
                have hy_in_b : 3 ∈ w ::ₘ (b1 + b2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (hy_eq3 ▸ hy_in_b2)))
                have hy_in_c : 3 ∈ v ::ₘ (c1 + c2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h3c))
                have hM_in_ber : 2 ∈ (w ::ₘ (b1 + b2)).erase 3 := by
                  rw [Multiset.mem_erase_of_ne (by decide)]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (hM_eq2 ▸ hM_in_b2)))
                have hw_in_ber : w ∈ (w ::ₘ (b1 + b2)).erase 3 := by
                  have hw4 : 4 ≤ w := by
                    by_contra hw3'; have hweq : w = 3 := by omega
                    have hwp_e : wp = 3 := by omega
                    exact hwp_in (hwp_e ▸ hy_eq3 ▸ hy_in_b2)
                  rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
                have h2_in_cer : 2 ∈ (v ::ₘ (c1 + c2)).erase 3 := by
                  rw [Multiset.mem_erase_of_ne (by decide)]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr h2c))
                have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase 3 := by
                  rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
                rw [hb_tot, hc_tot]
                have hsol := h2_c1_solve_opWB_eq (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (x0 := 3)
                  (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
                  (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs; omega)
                  (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
                  (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
                  (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_s_eq; omega)
                  (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_s_eq; omega)
                  (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
                  le_rfl (by clear * - hs1; omega) hy_in_b hy_in_c
                  ⟨2, hM_in_ber, w, hw_in_ber, by
                    have : wp ≠ 3 := fun h => hwp_in (h ▸ hy_eq3 ▸ hy_in_b2); omega⟩
                  ⟨2, h2_in_cer, v, hv_in_cer, by omega⟩
                  (Or.inr ⟨2, h2_in_cer, v, hv_in_cer, by omega⟩)
                by_cases hle : f1 ≤ f2
                · rw [max_eq_right hle, min_eq_left hle] at hsol
                  exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
                · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol
              · exfalso
                have hall2 : ∀ u ∈ c2, u = 2 := fun u hu => by
                  have := hc2_2 u hu; have := hgt u hu; have : u ≠ 3 := fun h => h3c (h ▸ hu); omega
                have hc2_s : c2.sum = 2 * c2.card := by
                  have h1' : c2 = Multiset.replicate c2.card 2 := Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
                  conv_lhs => rw [h1']
                  simp only [Multiset.sum_replicate, smul_eq_mul]; ring
                omega
          · push Not at h1
            have hy_lt_wp : y < wp := by
              have hne : y ≠ wp := fun h => hwp_in (h ▸ hy_in_b2); omega
            by_cases hy_in_c2 : y ∈ c2
            · have hM_in_c2 : M ∈ c2.erase y := by
                have hc2_eq := (Multiset.cons_erase hy_in_c2).symm
                have hs' := congrArg Multiset.sum hc2_eq; simp only [Multiset.sum_cons] at hs'
                have hne : c2.erase y ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at hs'; omega
                rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
                have hu_ge : M ≤ u := (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr
                  (by rw [show c2_l = c2 by simp [c2, hcf]]; exact (Multiset.cons_erase hy_in_c2) ▸ Multiset.mem_cons_of_mem hu))))).1
                have hu_le : u ≤ M := by
                  have h2' := (Multiset.cons_erase hu).symm
                  have hs2' := congrArg Multiset.sum h2'; simp only [Multiset.sum_cons] at hs2'; omega
                rwa [show u = M by omega] at hu
              have hy_in_b : y ∈ w ::ₘ (b1 + b2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy_in_b2))
              have hy_in_c : y ∈ v ::ₘ (c1 + c2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy_in_c2))
              have hM_in_ber : M ∈ (w ::ₘ (b1 + b2)).erase y := by
                rw [Multiset.mem_erase_of_ne (by omega)]
                exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hM_in_b2))
              have hw_in_ber : w ∈ (w ::ₘ (b1 + b2)).erase y := by
                rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
              have hM_in_cer : M ∈ (v ::ₘ (c1 + c2)).erase y := by
                have h1' : v ::ₘ (c1 + c2) = y ::ₘ v ::ₘ (c1 + c2.erase y) := by
                  conv_lhs => rw [(Multiset.cons_erase hy_in_c2).symm, Multiset.add_cons, Multiset.cons_swap]
                rw [h1', Multiset.erase_cons_head]
                exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hM_in_c2))
              have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase y := by
                rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
              rw [hb_tot, hc_tot]
              have hsol := h2_c1_solve_opWB_eq (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (x0 := y)
                (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
                (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs; omega)
                (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
                (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
                (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_s_eq; omega)
                (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_s_eq; omega)
                (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
                (by clear * - hM2 hMy; omega) (by clear * - hwp_s hy_lt_wp hs1; omega) hy_in_b hy_in_c
                ⟨M, hM_in_ber, w, hw_in_ber, by omega⟩ ⟨M, hM_in_cer, v, hv_in_cer, by omega⟩
                (Or.inl ⟨M, hM_in_ber, w, hw_in_ber, by omega⟩)
              by_cases hle : f1 ≤ f2
              · rw [max_eq_right hle, min_eq_left hle] at hsol
                exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
              · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol
            · have hc2_all : ∀ u ∈ c2, u + 2 = y := fun u hu => by
                have := hgt u hu; have := hlt3 u hu; have := h1 u hu
                have : u ≠ y := fun h => hy_in_c2 (h ▸ hu); omega
              rcases Multiset.exists_mem_of_ne_zero hc2_ne with ⟨z0, hz0⟩
              have hz0_eq : z0 + 2 = y := hc2_all z0 hz0
              have hz0_in_c2er : z0 ∈ c2.erase z0 := by
                have hne : c2.erase z0 ≠ 0 := by
                  intro h0; have h1' := (Multiset.cons_erase hz0).symm; rw [h0] at h1'
                  have hs' := congrArg Multiset.sum h1'; simp at hs'; omega
                rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, hu⟩
                have := hc2_all u ((Multiset.cons_erase hz0) ▸ Multiset.mem_cons_of_mem hu)
                rwa [show u = z0 by omega] at hu
              have hy_in_b : y ∈ w ::ₘ (b1 + b2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy_in_b2))
              have hz0_in_c : z0 ∈ v ::ₘ (c1 + c2) := Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz0))
              have hM_in_ber : M ∈ (w ::ₘ (b1 + b2)).erase y := by
                rw [Multiset.mem_erase_of_ne (by omega)]
                exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hM_in_b2))
              have hw_in_ber : w ∈ (w ::ₘ (b1 + b2)).erase y := by
                rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
              have hz0_in_cer : z0 ∈ (v ::ₘ (c1 + c2)).erase z0 := by
                have h1' : v ::ₘ (c1 + c2) = z0 ::ₘ v ::ₘ (c1 + c2.erase z0) := by
                  conv_lhs => rw [(Multiset.cons_erase hz0).symm, Multiset.add_cons, Multiset.cons_swap]
                rw [h1', Multiset.erase_cons_head]
                exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hz0_in_c2er))
              have hv_in_cer : v ∈ (v ::ₘ (c1 + c2)).erase z0 := by
                rw [Multiset.mem_erase_of_ne (by omega)]; exact Multiset.mem_cons_self _ _
              rw [hb_tot, hc_tot]
              have hsol := h2_c1_solve_opWW_diff2 (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (y0 := z0)
                (b := w ::ₘ (b1 + b2)) (c := v ::ₘ (c1 + c2))
                (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs; omega)
                (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hb1_2 u h1'; exact hb2_2 u h2')
                (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; rcases Multiset.mem_add.mp hu' with h1' | h2'; exact hc1_2 u h1'; exact hc2_2 u h2')
                (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hb_s_eq; omega)
                (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hc_s_eq; omega)
                (by simp only [Multiset.card_cons, Multiset.card_add]; clear * - hcard1 hcard2 hf1 hf2; omega)
                (hc2_2 z0 hz0) (by clear * - hwp_s hz0_eq hy_lt_wp hs1; omega)
                (hz0_eq.symm ▸ hy_in_b) hz0_in_c
                (hz0_eq.symm ▸ ⟨M, hM_in_ber, w, hw_in_ber, by clear * - hMy hyw hwp_w; omega⟩)
                ⟨z0, hz0_in_cer, v, hv_in_cer, by clear * - hz0_eq hyw hwp_lt_vp hvp_v; omega⟩
                (Or.inr ⟨z0, hz0_in_cer, v, hv_in_cer, by clear * - hz0_eq hyw hwp_lt_vp hvp_v; omega⟩)
              by_cases hle : f1 ≤ f2
              · rw [max_eq_right hle, min_eq_left hle] at hsol
                exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
              · rw [max_eq_left (by omega), min_eq_right (by omega)] at hsol; exact hsol
    · exfalso
      have h1 : b2.sum = M := by rw [hb2_eq_bf, hbf]; simp
      have h2 : y ≤ c2.sum := by simp [c2, hcf]
      omega
    · -- bf = {y}, cf = {M}, b2 = {y}!
      have hy_in_b2 : y ∈ b2 := by rw [hb2_eq_bf, hbf]; simp
      have hM_in_c2 : M ∈ c2 := by simp [c2, hcf]
      have hb2_s : b2.sum = y := by rw [hb2_eq_bf, hbf]; simp
      have hM3 : M + 3 ≤ y := by
        by_contra hlt
        have hc2l_s : c2_l.sum + M = y := by simp only [c2, hcf, Multiset.sum_add, Multiset.sum_singleton] at heq_sum; omega
        have hc2l_ne : c2_l ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at hc2l_s; omega
        rcases Multiset.exists_mem_of_ne_zero hc2l_ne with ⟨u, hu⟩
        have hu_M : M ≤ u := (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))).1
        have hu_le : u ≤ c2_l.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase hu); simp only [Multiset.sum_cons] at this; omega
        have hM_eq2 : M = 2 := by omega
        have hy_eq4 : y = 4 := by omega
        exact hndvd (by rw [hM_eq2, hy_eq4]; decide)
      rw [hb_tot, hc_tot]
      exact h2_eq_bridge_opWW hf1 hf2 hs1 hpqs hw3 hv3 hM2 hM3 (by omega)
        hb1_2 hb2_2 hc1_2 hc2_2 hy_in_b2 hM_in_c2 hcard2 hcard1 heq_sum hb_s_eq hc_s_eq
    · exfalso
      have h1 : b2.sum = 0 := by rw [hb2_eq_bf, hbf]; simp
      have h2 : M + y ≤ c2.sum := by simp [c2, hcf]
      omega

/-- Handles `w + v ≤ 8`: either solves directly via `split_r1_to_r2_const` / `opWB_eq` / `opWW_diff2`,
    or proves `b_allw ∨ c_allv ∨ both_sp1`! -/
private lemma h2_c2_wv9 {d p q s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwv8 : w + v ≤ 8)
    (hM2 : 2 ≤ M) (_hMy : M < y)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (h2_in_bf_if : 2 ∈ Lb → 2 ∈ bf) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (Lb ≠ [] ∧ ∀ x ∈ Lb, x = w) ∨
    (Lc ≠ [] ∧ ∀ z ∈ Lc, z = v) ∨
    (Lb ≠ [] ∧ Lc ≠ [] ∧ (∀ x ∈ Lb, w - 1 ≤ x) ∧ (∀ z ∈ Lc, v - 1 ≤ z)) := by
  set b := w ::ₘ (bf + (Lb : Multiset ℕ))
  set c := v ::ₘ (cf + (Lc : Multiset ℕ))
  have hb2 : ∀ u ∈ b, 2 ≤ u := fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
    rcases Multiset.mem_add.mp hu' with h1 | h2
    · exact le_trans hM2 (hbf_M u h1)
    · exact le_trans hM2 (hb_b u (Multiset.mem_coe.mp h2)).1
  have hc2 : ∀ u ∈ c, 2 ≤ u := fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
    rcases Multiset.mem_add.mp hu' with h1 | h2
    · exact le_trans hM2 (hcf_M u h1)
    · exact le_trans hM2 (hc_b u (Multiset.mem_coe.mp h2)).1
  have hb_s : b.sum = d := by simp [b, Multiset.sum_cons, Multiset.sum_add]; omega
  have hc_s : c.sum = d := by simp [c, Multiset.sum_cons, Multiset.sum_add]; omega
  have hbc_card : b.card + c.card = p + q - 2 := by
    simp only [b, c, Multiset.card_cons, Multiset.card_add, Multiset.coe_card]
    clear * - hbf_cf_card hcard hq4 hqp; omega
  have h1lt : 1 < (p + q) / Nat.gcd p q := by
    have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
    have hg_le_p : Nat.gcd p q ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p q)
    have hg_le_q : Nat.gcd p q ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p q)
    have h2le : 2 ≤ (p + q) / Nat.gcd p q := (Nat.le_div_iff_mul_le hg_pos).mpr (by omega)
    omega
  have h2_mem_ber_of_Lb : 2 ∈ Lb → 2 ∈ b.erase 2 := fun h2L => by
    have h2f : 2 ∈ bf := h2_in_bf_if h2L
    have h1 : b = 2 ::ₘ w ::ₘ (bf.erase 2 + (Lb : Multiset ℕ)) := by
      dsimp only [b]; conv_lhs => rw [(Multiset.cons_erase h2f).symm, Multiset.cons_add, Multiset.cons_swap]
    rw [h1, Multiset.erase_cons_head]
    exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr h2L)))
  by_cases hb_allw : Lb ≠ [] ∧ ∀ x ∈ Lb, x = w
  · exact Or.inr (Or.inl hb_allw)
  · by_cases hc_allv : Lc ≠ [] ∧ ∀ z ∈ Lc, z = v
    · exact Or.inr (Or.inr (Or.inl hc_allv))
    · by_cases hsp1 : Lb ≠ [] ∧ Lc ≠ [] ∧ (∀ x ∈ Lb, w - 1 ≤ x) ∧ (∀ z ∈ Lc, v - 1 ≤ z)
      · exact Or.inr (Or.inr (Or.inr hsp1))
      · left
        have hwv_cases : (w = 3 ∧ v = 4) ∨ (w = 3 ∧ v = 5) ∨ (w = 4 ∧ v = 4) := by omega
        rcases hwv_cases with ⟨hw3, hv4⟩ | ⟨hw3, hv5⟩ | ⟨hw4, hv4⟩
        · have hwp_e : wp = 3 := by omega
          have hvp_e : vp = 4 := by omega
          have h2_in_b : 2 ∈ b := by
            rcases hb_nc with ⟨u, hu, t, ht, hut⟩
            have ht3 : t ≤ 3 := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
              rcases Multiset.mem_add.mp ht' with h1 | h2
              · have := hbf_wp t h1; omega
              · have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
            have hu2 := hb2 u hu; rwa [show u = 2 by omega] at hu
          have h2_in_c : 2 ∈ c := by
            rcases hsp2 with ⟨u, hu, t, ht, hut⟩ | ⟨u, hu, t, ht, hut⟩
            · exfalso
              have ht3 : t ≤ 3 := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                rcases Multiset.mem_add.mp ht' with h1 | h2
                · have := hbf_wp t h1; omega
                · have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
              have hu2 := hb2 u hu; omega
            · have ht4 : t ≤ 4 := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                rcases Multiset.mem_add.mp ht' with h1 | h2
                · have := hcf_vp t h1; omega
                · have := (hc_b t (Multiset.mem_coe.mp h2)).2; omega
              have hu2 := hc2 u hu; rwa [show u = 2 by omega] at hu
          have h4_in_c : 4 ∈ c := hv4 ▸ Multiset.mem_cons_self v _
          have h4_in_cer : 4 ∈ c.erase 4 := by
            rw [show c = 4 ::ₘ (cf + (Lc : Multiset ℕ)) by dsimp only [c]; rw [hv4], Multiset.erase_cons_head]
            exact hvp_e ▸ hvp_in_c
          have h2_in_cer : 2 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_in_c
          have h2_in_Lb : 2 ∈ Lb := by
            by_contra hno
            have hall3 : ∀ x ∈ Lb, x = 3 := fun x hx => by
              have h1 := (hb_b x hx).1; have h2 := (hb_b x hx).2
              have h3 : x ≠ 2 := fun h => hno (h ▸ hx); omega
            by_cases hne : Lb ≠ []
            · exact hb_allw ⟨hne, fun x hx => by rw [hw3]; exact hall3 x hx⟩
            · push Not at hne
              have h2_bf : 2 ∈ bf := by
                rcases Multiset.mem_cons.mp h2_in_b with h | h; omega
                rw [hne] at h; simpa using h
              have h1 := (Multiset.cons_erase h2_bf).symm
              have hs' := congrArg Multiset.sum h1
              have hc' := congrArg Multiset.card h1
              simp only [Multiset.sum_cons, Multiset.card_cons] at hs' hc'
              have her_le : (bf.erase 2).sum ≤ 3 := by
                have hc1 : (bf.erase 2).card ≤ 1 := by omega
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1'
                · rw [Multiset.card_eq_zero.mp h0]; simp
                · rcases Multiset.card_eq_one.mp h1' with ⟨z, hz⟩
                  rw [hz, Multiset.sum_singleton]
                  have := hbf_wp z (h1 ▸ Multiset.mem_cons_of_mem (hz ▸ Multiset.mem_singleton_self z)); omega
              rw [hne, List.sum_nil] at hb_sum; omega
          exact h2_swap_bc (h2_c1_solve_opWW_diff2 hq4 hqp hs1 hpqs hc2 hb2 hc_s hb_s (by clear * - hbc_card; omega)
            (y0 := 2) le_rfl (by clear * - hs1; omega)
            h4_in_c h2_in_b
            ⟨2, h2_in_cer, 4, h4_in_cer, by decide⟩
            ⟨2, h2_mem_ber_of_Lb h2_in_Lb, 3, (Multiset.mem_erase_of_ne (by decide)).mpr (hw3 ▸ Multiset.mem_cons_self w _), by decide⟩
            (Or.inl ⟨2, h2_in_cer, 4, h4_in_cer, by decide⟩))
        · have hwp_e : wp = 3 := by omega
          have h2_in_b : 2 ∈ b := by
            rcases hb_nc with ⟨u, hu, t, ht, hut⟩
            have ht3 : t ≤ 3 := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
              rcases Multiset.mem_add.mp ht' with h1 | h2
              · have := hbf_wp t h1; omega
              · have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
            have hu2 := hb2 u hu; rwa [show u = 2 by omega] at hu
          have h3_in_b : 3 ∈ b := hw3 ▸ Multiset.mem_cons_self w _
          have h3_in_ber : 3 ∈ b.erase 3 := by
            rw [show b = 3 ::ₘ (bf + (Lb : Multiset ℕ)) by dsimp only [b]; rw [hw3], Multiset.erase_cons_head]
            exact hwp_e ▸ hwp_in_b
          have h2_in_ber3 : 2 ∈ b.erase 3 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_in_b
          have hle3_c : ∃ u ∈ c, u ≤ 3 := by
            rcases hsp2 with ⟨u, hu, t, ht, hut⟩ | ⟨u, hu, t, ht, hut⟩
            · exfalso
              have ht3 : t ≤ 3 := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                rcases Multiset.mem_add.mp ht' with h1 | h2
                · have := hbf_wp t h1; omega
                · have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
              have := hb2 u hu; omega
            · have ht5 : t ≤ 5 := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                rcases Multiset.mem_add.mp ht' with h1 | h2
                · have := hcf_vp t h1; omega
                · have := (hc_b t (Multiset.mem_coe.mp h2)).2; omega
              exact ⟨u, hu, by omega⟩
          rcases hle3_c with ⟨u0, hu0, hu0_3⟩
          by_cases hvp5 : vp = 5
          · have h5_in_c : 5 ∈ c := hv5 ▸ Multiset.mem_cons_self v _
            have h5_in_cer : 5 ∈ c.erase 5 := by
              rw [show c = 5 ::ₘ (cf + (Lc : Multiset ℕ)) by dsimp only [c]; rw [hv5], Multiset.erase_cons_head]
              exact hvp5 ▸ hvp_in_c
            have hu0_in_cer : u0 ∈ c.erase 5 := (Multiset.mem_erase_of_ne (by omega)).mpr hu0
            have hs2 : 2 ≤ s := by
              have hb_ge : 2 * b.card + 2 ≤ b.sum := by
                have h1 := (Multiset.cons_erase h3_in_b).symm
                have h2 := (Multiset.cons_erase h3_in_ber).symm
                have h3 := h2_ms_ge_sum (m := (b.erase 3).erase 3) (k := 2)
                  (fun u hu => hb2 u (h1 ▸ Multiset.mem_cons_of_mem (h2 ▸ Multiset.mem_cons_of_mem hu)))
                have hc1 := congrArg Multiset.card h1; have hc2' := congrArg Multiset.card h2
                have hs1' := congrArg Multiset.sum h1; have hs2' := congrArg Multiset.sum h2
                simp only [Multiset.card_cons, Multiset.sum_cons] at hc1 hc2' hs1' hs2'
                clear * - h3 hc1 hc2' hs1' hs2'; omega
              have hc_ge : 2 * c.card + 6 ≤ c.sum := by
                have h1 := (Multiset.cons_erase h5_in_c).symm
                have h2 := (Multiset.cons_erase h5_in_cer).symm
                have h3 := h2_ms_ge_sum (m := (c.erase 5).erase 5) (k := 2)
                  (fun u hu => hc2 u (h1 ▸ Multiset.mem_cons_of_mem (h2 ▸ Multiset.mem_cons_of_mem hu)))
                have hc1 := congrArg Multiset.card h1; have hc2' := congrArg Multiset.card h2
                have hs1' := congrArg Multiset.sum h1; have hs2' := congrArg Multiset.sum h2
                simp only [Multiset.card_cons, Multiset.sum_cons] at hc1 hc2' hs1' hs2'
                clear * - h3 hc1 hc2' hs1' hs2'; omega
              clear * - hb_ge hc_ge hb_s hc_s hbc_card hpqs; omega
            exact h2_swap_bc (h2_c1_solve_opWW_diff2 hq4 hqp hs1 hpqs hc2 hb2 hc_s hb_s (by clear * - hbc_card; omega)
              (y0 := 3) (by decide) (by clear * - hs2; omega)
              h5_in_c h3_in_b
              ⟨u0, hu0_in_cer, 5, h5_in_cer, by omega⟩
              ⟨2, h2_in_ber3, 3, h3_in_ber, by decide⟩
              (Or.inl ⟨u0, hu0_in_cer, 5, h5_in_cer, by omega⟩))
          · have hvp4 : vp = 4 := by omega
            have h4_in_c : 4 ∈ c := Multiset.mem_cons_of_mem (hvp4 ▸ hvp_in_c)
            have h5_in_cer4 : 5 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr (hv5 ▸ Multiset.mem_cons_self v _)
            have hu0_cer4 : u0 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by omega)).mpr hu0
            have h2_in_Lb : 2 ∈ Lb := by
              by_contra hno
              have hall3 : ∀ x ∈ Lb, x = 3 := fun x hx => by
                have := (hb_b x hx).1; have := (hb_b x hx).2; have : x ≠ 2 := fun h => hno (h ▸ hx); omega
              by_cases hne : Lb ≠ []
              · exact hb_allw ⟨hne, fun x hx => by rw [hw3]; exact hall3 x hx⟩
              · push Not at hne
                have h2_bf : 2 ∈ bf := by
                  rcases Multiset.mem_cons.mp h2_in_b with h | h; omega
                  rw [hne] at h; simpa using h
                have h1 := (Multiset.cons_erase h2_bf).symm
                have hs' := congrArg Multiset.sum h1
                have hc' := congrArg Multiset.card h1
                simp only [Multiset.sum_cons, Multiset.card_cons] at hs' hc'
                have her_le : (bf.erase 2).sum ≤ 3 := by
                  have hc1 : (bf.erase 2).card ≤ 1 := by omega
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1'
                  · rw [Multiset.card_eq_zero.mp h0]; simp
                  · rcases Multiset.card_eq_one.mp h1' with ⟨z, hz⟩
                    rw [hz, Multiset.sum_singleton]
                    have := hbf_wp z (h1 ▸ Multiset.mem_cons_of_mem (hz ▸ Multiset.mem_singleton_self z)); omega
                rw [hne, List.sum_nil] at hb_sum; omega
            exact h2_swap_bc (h2_c1_solve_opWW_diff2 hq4 hqp hs1 hpqs hc2 hb2 hc_s hb_s (by clear * - hbc_card; omega)
              (y0 := 2) le_rfl (by clear * - hs1; omega)
              h4_in_c h2_in_b
              ⟨u0, hu0_cer4, 5, h5_in_cer4, by omega⟩
              ⟨2, h2_mem_ber_of_Lb h2_in_Lb, 3, (Multiset.mem_erase_of_ne (by decide)).mpr h3_in_b, by decide⟩
              (Or.inl ⟨u0, hu0_cer4, 5, h5_in_cer4, by omega⟩))
        · have hwp_e : wp = 3 := by omega
          have hvp_e : vp = 4 := by omega
          have h4_in_b : 4 ∈ b := hw4 ▸ Multiset.mem_cons_self w _
          have h4_in_c : 4 ∈ c := hv4 ▸ Multiset.mem_cons_self v _
          have h4_in_cer : 4 ∈ c.erase 4 := by
            rw [show c = 4 ::ₘ (cf + (Lc : Multiset ℕ)) by dsimp only [c]; rw [hv4], Multiset.erase_cons_head]
            exact hvp_e ▸ hvp_in_c
          have h3_in_ber4 : 3 ∈ b.erase 4 := by
            rw [show b = 4 ::ₘ (bf + (Lb : Multiset ℕ)) by dsimp only [b]; rw [hw4], Multiset.erase_cons_head]
            exact hwp_e ▸ hwp_in_b
          by_cases h2_in_b : 2 ∈ b
          · have h2_in_ber4 : 2 ∈ b.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_in_b
            by_cases h2_in_c : 2 ∈ c
            · have h2_in_cer4 : 2 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_in_c
              have hs2 : 2 ≤ s := by
                have hb_ge : 2 * b.card + 3 ≤ b.sum := by
                  have h1 := (Multiset.cons_erase h4_in_b).symm
                  have h2 := (Multiset.cons_erase h3_in_ber4).symm
                  have h3 := h2_ms_ge_sum (m := (b.erase 4).erase 3) (k := 2)
                    (fun u hu => hb2 u (h1 ▸ Multiset.mem_cons_of_mem (h2 ▸ Multiset.mem_cons_of_mem hu)))
                  have hc1 := congrArg Multiset.card h1; have hc2' := congrArg Multiset.card h2
                  have hs1' := congrArg Multiset.sum h1; have hs2' := congrArg Multiset.sum h2
                  simp only [Multiset.card_cons, Multiset.sum_cons] at hc1 hc2' hs1' hs2'
                  clear * - h3 hc1 hc2' hs1' hs2'; omega
                have hc_ge : 2 * c.card + 4 ≤ c.sum := by
                  have h1 := (Multiset.cons_erase h4_in_c).symm
                  have h2 := (Multiset.cons_erase h4_in_cer).symm
                  have h3 := h2_ms_ge_sum (m := (c.erase 4).erase 4) (k := 2)
                    (fun u hu => hc2 u (h1 ▸ Multiset.mem_cons_of_mem (h2 ▸ Multiset.mem_cons_of_mem hu)))
                  have hc1 := congrArg Multiset.card h1; have hc2' := congrArg Multiset.card h2
                  have hs1' := congrArg Multiset.sum h1; have hs2' := congrArg Multiset.sum h2
                  simp only [Multiset.card_cons, Multiset.sum_cons] at hc1 hc2' hs1' hs2'
                  clear * - h3 hc1 hc2' hs1' hs2'; omega
                clear * - hb_ge hc_ge hb_s hc_s hbc_card hpqs; omega
              exact h2_c1_solve_opWB_eq hq4 hqp hs1 hpqs hb2 hc2 hb_s hc_s hbc_card (by decide) (by clear * - hs2; omega)
                h4_in_b h4_in_c ⟨2, h2_in_ber4, 3, h3_in_ber4, by decide⟩
                ⟨2, h2_in_cer4, 4, h4_in_cer, by decide⟩ (Or.inr ⟨2, h2_in_cer4, 4, h4_in_cer, by decide⟩)
            · have hc_ge3 : ∀ u ∈ c, 3 ≤ u := fun u hu => by
                have := hc2 u hu; have : u ≠ 2 := fun h => h2_in_c (h ▸ hu); omega
              have h3_in_c : 3 ∈ c := by
                rcases hc_nc with ⟨u, hu, t, ht, hut⟩
                have ht4 : t ≤ 4 := by
                  rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                  rcases Multiset.mem_add.mp ht' with h1 | h2
                  · have := hcf_vp t h1; omega
                  · have := (hc_b t (Multiset.mem_coe.mp h2)).2; omega
                have := hc_ge3 u hu; rwa [show u = 3 by omega] at hu
              by_cases h2_in_Lb : 2 ∈ Lb
              · have h4_ber2 : 4 ∈ b.erase 2 := (Multiset.mem_erase_of_ne (by decide)).mpr h4_in_b
                have h3_cer4 : 3 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h3_in_c
                exact h2_swap_bc (h2_c1_solve_opWW_diff2 hq4 hqp hs1 hpqs hc2 hb2 hc_s hb_s (by clear * - hbc_card; omega)
                  (y0 := 2) le_rfl (by clear * - hs1; omega)
                  h4_in_c h2_in_b
                  ⟨3, h3_cer4, 4, h4_in_cer, by decide⟩
                  ⟨2, h2_mem_ber_of_Lb h2_in_Lb, 4, h4_ber2, by decide⟩
                  (Or.inr ⟨2, h2_mem_ber_of_Lb h2_in_Lb, 4, h4_ber2, by decide⟩))
              · exfalso
                have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
                  have := (hb_b x hx).1; have : x ≠ 2 := fun h => h2_in_Lb (h ▸ hx); omega
                have hLc_ge3 : ∀ z ∈ Lc, 3 ≤ z := fun z hz =>
                  hc_ge3 z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hz))))
                have h2_bf : 2 ∈ bf := by
                  rcases Multiset.mem_cons.mp h2_in_b with h | h; omega
                  rcases Multiset.mem_add.mp h with h1 | h2
                  · exact h1
                  · exact absurd (Multiset.mem_coe.mp h2) h2_in_Lb
                have hLb_ne : Lb ≠ [] := by
                  intro h0
                  have h1 := (Multiset.cons_erase h2_bf).symm
                  have hs' := congrArg Multiset.sum h1
                  have hc' := congrArg Multiset.card h1
                  simp only [Multiset.sum_cons, Multiset.card_cons] at hs' hc'
                  have her_le : (bf.erase 2).sum ≤ 3 := by
                    have hc1 : (bf.erase 2).card ≤ 1 := by omega
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0' | h1'
                    · rw [Multiset.card_eq_zero.mp h0']; simp
                    · rcases Multiset.card_eq_one.mp h1' with ⟨z, hz⟩
                      rw [hz, Multiset.sum_singleton]
                      have := hbf_wp z (h1 ▸ Multiset.mem_cons_of_mem (hz ▸ Multiset.mem_singleton_self z)); omega
                  rw [h0, List.sum_nil] at hb_sum
                  have hd9' : d = 9 := by omega
                  have hc_ge11 : 11 ≤ c.sum := by
                    have h3_in_cer : 3 ∈ c.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h3_in_c
                    have h1' := (Multiset.cons_erase h4_in_c).symm
                    have h2' := (Multiset.cons_erase h4_in_cer).symm
                    have h3' : 3 ∈ (c.erase 4).erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h3_in_cer
                    have h4' := (Multiset.cons_erase h3').symm
                    have hs1' := congrArg Multiset.sum h1'
                    have hs2' := congrArg Multiset.sum h2'
                    have hs4' := congrArg Multiset.sum h4'
                    simp only [Multiset.sum_cons] at hs1' hs2' hs4'; omega
                  omega
                have hLc_ne : Lc ≠ [] := by
                  intro h0
                  have hcf_c1 : cf.card ≤ 1 := by
                    have := congrArg Multiset.card (Multiset.cons_erase h2_bf)
                    simp only [Multiset.card_cons] at this; omega
                  have hcf_s4 : cf.sum ≤ 4 := by
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcf_c1 with h0' | h1'
                    · rw [Multiset.card_eq_zero.mp h0']; simp
                    · rcases Multiset.card_eq_one.mp h1' with ⟨z, hz⟩
                      rw [hz, Multiset.sum_singleton]
                      have := hcf_vp z (hz ▸ Multiset.mem_singleton_self z); omega
                  rw [h0, List.sum_nil] at hc_sum; omega
                exact hsp1 ⟨hLb_ne, hLc_ne, fun x hx => by have := hLb_ge3 x hx; omega,
                  fun z hz => by have := hLc_ge3 z hz; omega⟩
          · have hball3 : ∀ x ∈ bf + (Lb : Multiset ℕ), x = 3 := fun x hx => by
              have h1 : 2 ≤ x := hb2 x (Multiset.mem_cons_of_mem hx)
              have h2 : x ≠ 2 := fun h => h2_in_b (Multiset.mem_cons_of_mem (h ▸ hx))
              have h3 : x ≤ 3 := by
                rcases Multiset.mem_add.mp hx with h1' | h2'
                · have := hbf_wp x h1'; omega
                · have := (hb_b x (Multiset.mem_coe.mp h2')).2; omega
              omega
            have hb_form : b = 4 ::ₘ Multiset.replicate (b.card - 1) 3 := by
              dsimp only [b]; rw [hw4]; congr 1
              rw [Multiset.eq_replicate]
              exact ⟨by simp [Multiset.card_cons], hball3⟩
            have hmk : 3 * b.card + 1 = d := by
              have := congrArg Multiset.sum hb_form
              rw [hb_s, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
              have hb3 : 2 ≤ b.card := by
                have := congrArg Multiset.card (Multiset.cons_erase hwp_in_b)
                simp only [b, Multiset.card_cons] at this ⊢; omega
              omega
            have hc_ne : c ≠ 0 := by intro h; rw [h, Multiset.sum_zero] at hc_s; omega
            have hsol := split_r1_to_r2_const (h := 1) (m := 3) (k := b.card) (b1 := 1)
              le_rfl (by omega) (by omega) hs1 hpqs (by decide)
              (by
                have h2c : 2 ≤ b.card := by
                  have := congrArg Multiset.card (Multiset.cons_erase hwp_in_b)
                  simp only [b, Multiset.card_cons] at this ⊢; omega
                by_contra hlt; have hb2' : b.card = 2 := by omega
                rw [hb2'] at hmk; omega)
              le_rfl h1lt hmk hc_ne (fun y hy => by have := hc2 y hy; omega) hc_s
              (by omega)
            exact h2_real_cast rfl rfl hb_form.symm rfl hsol

/-- Inverse `+1` bridge: whenever `opWB(wp, vp)` hits equal sums `b2.sum = (vp - wp + 1) + c2.sum`,
    putting `wp` back into `b2` and `vp` back into `c2` gives `b2_dir.sum = c2_dir.sum + 1`,
    hence `gcd = 1` automatically for direct glue! -/
private lemma h2_c2_opwb_eq_to_dir {d f1 f2 s wp vp w v : ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwv8 : 8 ≤ w + v)
    (hb1_2 : ∀ u ∈ b1, 2 ≤ u) (hb2_2 : ∀ u ∈ b2, 2 ≤ u)
    (hc1_2 : ∀ u ∈ c1, 2 ≤ u) (hc2_2 : ∀ u ∈ c2, 2 ≤ u)
    (hcard2 : b2.card + c2.card = f2 - 3) (hcard1 : b1.card + c1.card = f1 - 3)
    (heq : b2.sum = (vp - wp + 1) + c2.sum)
    (hb_sum : b1.sum + b2.sum + wp + w = d) (hc_sum : c1.sum + c2.sum + vp + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ wp ::ₘ (b1 + b2) ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (c1 + c2) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := wp ::ₘ b2
  set c2' := vp ::ₘ c2
  have hb2'_s : b2'.sum = wp + b2.sum := Multiset.sum_cons wp b2
  have hc2'_s : c2'.sum = vp + c2.sum := Multiset.sum_cons vp c2
  have hdiff : c2'.sum + 1 = b2'.sum := by clear * - hb2'_s hc2'_s heq hwp_lt_vp; omega
  have h2b2' : 2 * b2'.card ≤ b2'.sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
  have h2c2' : 2 * c2'.card ≤ c2'.sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc2_2 u hu')
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum hb1_2
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum hc1_2
  set d2 := b2'.sum + 1
  have hd2_lo : f2 ≤ d2 := by
    have hc' : b2'.card + c2'.card = f2 - 1 := by simp [b2', c2']; omega
    clear * - h2b2' h2c2' hc' hdiff d2; omega
  have hd2_hi : d2 ≤ f2 + s := by
    dsimp only [d2]; clear * - hb_sum hc_sum hb2'_s hc2'_s hdiff h2b1 h2c1 hcard1 hwv8 hpqs; omega
  have ht2 : HasR1Edge d2 f2 (1 ::ₘ b2') (2 ::ₘ c2') 1 2 := by
    have hr := h2_hasR1Edge_h0_of_diff_one (d2 := d2) (w2 := 1) (v2 := 2)
      (b2 := b2') (c2 := c2') le_rfl (by decide)
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hb2_2 u hu')
      (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; exact hc2_2 u hu')
      (by dsimp only [d2]; omega) (by dsimp only [d2]; clear * - hdiff; omega) (Or.inr hdiff)
    rwa [show b2'.card + c2'.card + 1 = f2 by simp only [b2', c2', Multiset.card_cons]; omega] at hr
  have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := w) (v := v)
    (w1 := w - 1) (w2 := 1) (v1 := v - 2) (v2 := 2) (d2 := d2)
    (b1 := b1) (b2 := b2') (c1 := c1) (c2 := c2')
    hf1 hf2 hs1 hpqs hd2_lo hd2_hi (by omega) le_rfl (by omega) (by decide)
    (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_2 u hu; omega) (fun u hu => by have := hc1_2 u hu; omega)
    (by dsimp only [d2]; clear * - hb_sum hb2'_s hwp3 hwp_w; omega)
    (by dsimp only [d2]; clear * - hc_sum hc2'_s hdiff hvp_v hwp3 hwp_lt_vp; omega)
    (by simp only [Multiset.card_cons]; omega) ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · dsimp only [b2']; simp only [Multiset.add_cons]
  · dsimp only [c2']; simp only [Multiset.add_cons]

/-- Single-`d2` dispatch helper for `h2_c2_sp1_at_f2`. -/
private lemma h2_c2_sp1_try_d {d f1 f2 s M y wp vp w v k kc sb sc d2 : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwp_s : wp - 3 ≤ s)
    (hw4 : 4 ≤ w)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_c3 : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc_c3 : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = f1 + f2 - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp))
    (hsb_def : sb = bf.sum) (hsc_def : sc = cf.sum)
    (hgb1 : maxGapOk 1 Lb) (hgc1 : maxGapOk 1 Lc)
    (hk_le : k ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hkkc : k + kc = f2 - 3)
    (hmn_b_le : minSum Lb k ≤ maxSum Lb k) (hmn_c_le : minSum Lc kc ≤ maxSum Lc kc)
    (hd_f2 : f2 ≤ d2) (hd_fs : d2 ≤ f2 + s)
    (hbd_lo : sb + minSum Lb k + 1 ≤ d2) (hcd_lo : sc + minSum Lc kc + 1 ≤ d2)
    (hbd_hi : d2 ≤ sb + maxSum Lb k + w - 1) (hcd_hi : d2 ≤ sc + maxSum Lc kc + v - 1)
    (hn1 : ¬ (d2 = sb + minSum Lb k + 1 ∧ d2 = sc + minSum Lc kc + 1))
    (hn_tb : ¬ (d2 = sb + maxSum Lb k + w - 1 ∧ sc + maxSum Lc kc + v - 2 ≤ d2))
    (hn_tc : ¬ (d2 = sc + maxSum Lc kc + v - 1 ∧ sb + maxSum Lb k + w - 2 ≤ d2))
    (hn_be : ¬ (d2 = sb + maxSum Lb k + w - 1 ∧ sb + maxSum Lb k = sc + minSum Lc kc))
    (hn_ce : ¬ (d2 = sc + maxSum Lc kc + v - 1 ∧ sc + maxSum Lc kc = sb + minSum Lb k)) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hv4 : 4 ≤ v := by clear * - hwp3 hwp_lt_vp hvp_v; omega
  obtain ⟨Ab, hAb_def⟩ : ∃ x, x = max (minSum Lb k) (d2 - sb - (w - 1)) := ⟨_, rfl⟩
  obtain ⟨Bb, hBb_def⟩ : ∃ x, x = min (maxSum Lb k) (d2 - sb - 1) := ⟨_, rfl⟩
  obtain ⟨Ac, hAc_def⟩ : ∃ x, x = max (minSum Lc kc) (d2 - sc - (v - 1)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc_def⟩ : ∃ x, x = min (maxSum Lc kc) (d2 - sc - 1) := ⟨_, rfl⟩
  have hAb1 : minSum Lb k ≤ Ab := hAb_def ▸ le_max_left _ _
  have hAb2' : d2 - sb - (w - 1) ≤ Ab := hAb_def ▸ le_max_right _ _
  have hAb_or : Ab = minSum Lb k ∨ Ab = d2 - sb - (w - 1) := hAb_def ▸ max_choice _ _
  have hBb1 : Bb ≤ maxSum Lb k := hBb_def ▸ min_le_left _ _
  have hBb2' : Bb ≤ d2 - sb - 1 := hBb_def ▸ min_le_right _ _
  have hBb_or : Bb = maxSum Lb k ∨ Bb = d2 - sb - 1 := hBb_def ▸ min_choice _ _
  have hAc1 : minSum Lc kc ≤ Ac := hAc_def ▸ le_max_left _ _
  have hAc2' : d2 - sc - (v - 1) ≤ Ac := hAc_def ▸ le_max_right _ _
  have hAc_or : Ac = minSum Lc kc ∨ Ac = d2 - sc - (v - 1) := hAc_def ▸ max_choice _ _
  have hBc1 : Bc ≤ maxSum Lc kc := hBc_def ▸ min_le_left _ _
  have hBc2' : Bc ≤ d2 - sc - 1 := hBc_def ▸ min_le_right _ _
  have hBc_or : Bc = maxSum Lc kc ∨ Bc = d2 - sc - 1 := hBc_def ▸ min_choice _ _
  have hAb_le : Ab ≤ Bb := by clear * - hAb_or hBb_or hbd_lo hbd_hi hmn_b_le hw4; omega
  have hAc_le : Ac ≤ Bc := by clear * - hAc_or hBc_or hcd_lo hcd_hi hmn_c_le hv4; omega
  have hsolve_pair : ∀ sB sC, Ab ≤ sB → sB ≤ Bb → Ac ≤ sC → sC ≤ Bc →
      sb + sB ≠ sc + sC →
      3 ≤ (w - (d2 - sb - sB)) + (v - (d2 - sc - sC)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z := fun sB sC hBl hBh hCl hCh hne hhi3 => by
    rcases discrete_ivt_sorted hsb hgb1 hk_le le_rfl (le_trans hAb1 hBl)
        (le_trans hBh hBb1) (Or.inr (Or.inr (by clear * -; omega))) with
      ⟨b2', b1', hspb', hb2c', hb2s1, hb2s2⟩
    rcases discrete_ivt_sorted hsc hgc1 hkc_le le_rfl (le_trans hAc1 hCl)
        (le_trans hCh hBc1) (Or.inr (Or.inr (by clear * -; omega))) with
      ⟨c2', c1', hspc', hc2c', hc2s1, hc2s2⟩
    have hb2_eq : b2'.sum = sB := by clear * - hb2s1 hb2s2; omega
    have hc2_eq : c2'.sum = sC := by clear * - hc2s1 hc2s2; omega
    have h2g : 2 * ((bf + b2') + (cf + c2')).gcd ≤ M := by
      apply h2_two_mul_gcd_le_of_nondiv hM2 _ _ hndvd
      · rcases Multiset.mem_add.mp hM_in with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
      · rcases Multiset.mem_add.mp hy_in with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h2)))
    have hspb_s : (Lb : Multiset ℕ) = b1' + b2' := by rw [hspb', add_comm]
    have hspc_s : (Lc : Multiset ℕ) = c1' + c2' := by rw [hspc', add_comm]
    have hb_s_eq : b1'.sum + b2'.sum = Lb.sum := by
      have h1 := congrArg Multiset.sum hspb_s; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1; omega
    have hc_s_eq : c1'.sum + c2'.sum = Lc.sum := by
      have h1 := congrArg Multiset.sum hspc_s; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1; omega
    have hb_c_eq : b1'.card + b2'.card = Lb.length := by
      have h1 := congrArg Multiset.card hspb_s; simp only [Multiset.coe_card, Multiset.card_add] at h1; clear * - h1; omega
    have hc_c_eq : c1'.card + c2'.card = Lc.length := by
      have h1 := congrArg Multiset.card hspc_s; simp only [Multiset.coe_card, Multiset.card_add] at h1; clear * - h1; omega
    have ht2 : HasR1Edge d2 f2 ((d2 - sb - sB) ::ₘ (bf + b2')) ((d2 - sc - sC) ::ₘ (cf + c2'))
        (d2 - sb - sB) (d2 - sc - sC) := by
      have hr := h2_hasR1Edge_h0_of_2g_le_M (d := d2) (w := d2 - sb - sB) (v := d2 - sc - sC) (M := M)
        (br := bf + b2') (cr := cf + c2') (by clear * - hBh hBb2' hbd_lo; omega)
        (by clear * - hCh hBc2' hcd_lo; omega) (by clear * - hne hBh hBb2' hCh hBc2' hbd_lo hcd_lo; omega) hM2
        (fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact hbf_M x h1
          · exact (hb_b x (Multiset.mem_coe.mp (hspb_s ▸ Multiset.mem_add.mpr (Or.inr h2)))).1)
        (fun z hz => by
          rcases Multiset.mem_add.mp hz with h1 | h2
          · exact hcf_M z h1
          · exact (hc_b z (Multiset.mem_coe.mp (hspc_s ▸ Multiset.mem_add.mpr (Or.inr h2)))).1)
        (by simp only [Multiset.sum_add, ← hsb_def, hb2_eq]; clear * - hBh hBb2' hbd_lo; omega)
        (by simp only [Multiset.sum_add, ← hsc_def, hc2_eq]; clear * - hCh hBc2' hcd_lo; omega) h2g
      rwa [show (bf + b2').card + (cf + c2').card + 1 = f2 by
        simp only [Multiset.card_add]; clear * - hbf_cf_card hb2c' hc2c' hkkc hf2; omega] at hr
    have hgl := h2_direct_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (w := w) (v := v)
      (w1 := w - (d2 - sb - sB)) (w2 := d2 - sb - sB) (v1 := v - (d2 - sc - sC)) (v2 := d2 - sc - sC)
      (d2 := d2) (b1 := b1') (b2 := bf + b2') (c1 := c1') (c2 := cf + c2')
      hf1 hf2 hs1 hpqs hd_f2 hd_fs
      (by clear * - hBl hAb2' hBh hBb2' hbd_lo hw4; omega) (by clear * - hBh hBb2' hbd_lo; omega)
      (by clear * - hCl hAc2' hCh hBc2' hcd_lo hv4; omega) (by clear * - hCh hBc2' hcd_lo; omega)
      (by clear * - hBl hAb2' hBh hBb2' hbd_lo hw4; omega) (by clear * - hCl hAc2' hCh hBc2' hcd_lo hv4; omega)
      hhi3
      (fun x hx => by have h1 := (hb_b x (Multiset.mem_coe.mp (hspb_s ▸ Multiset.mem_add.mpr (Or.inl hx)))).1; clear * - h1 hM2; omega)
      (fun z hz => by have h1 := (hc_b z (Multiset.mem_coe.mp (hspc_s ▸ Multiset.mem_add.mpr (Or.inl hz)))).1; clear * - h1 hM2; omega)
      (by clear * - hb_sum hsb_def hb_s_eq hb2_eq hBl hAb2' hBh hBb2' hbd_lo hw4; omega)
      (by clear * - hc_sum hsc_def hc_s_eq hc2_eq hCl hAc2' hCh hBc2' hcd_lo hv4; omega)
      (by simp only [Multiset.card_cons]; clear * - hb_c_eq hc_c_eq hb2c' hc2c' hcard hkkc hf1 hf2; omega) ht2
    refine h2_real_cast rfl rfl ?_ ?_ hgl
    · rw [hspb_s]; congr 1; ac_rfl
    · rw [hspc_s]; congr 1; ac_rfl
  by_cases hAb_lt : Ab < Bb
  · by_cases hAc_lt : Ac < Bc
    · by_cases hne1 : sb + (Ab + 1) ≠ sc + Ac
      · exact hsolve_pair (Ab + 1) Ac (by clear * -; omega) (by clear * - hAb_lt; omega) le_rfl hAc_le hne1
          (by clear * - hAb2' hAc2' hAb_lt hBb2' hBc2' hw4 hv4; omega)
      · exact hsolve_pair Ab (Ac + 1) le_rfl hAb_le (by clear * -; omega) (by clear * - hAc_lt; omega)
          (by clear * - hne1; omega)
          (by clear * - hAb2' hAc2' hAc_lt hBb2' hBc2' hw4 hv4; omega)
    · by_cases hAb2 : Ab + 2 ≤ Bb
      · by_cases hne1 : sb + (Ab + 1) ≠ sc + Ac
        · exact hsolve_pair (Ab + 1) Ac (by clear * -; omega) (by clear * - hAb2; omega) le_rfl hAc_le hne1
            (by clear * - hAb2' hAc2' hAb2 hBb2' hBc2' hw4 hv4; omega)
        · exact hsolve_pair (Ab + 2) Ac (by clear * -; omega) hAb2 le_rfl hAc_le (by clear * - hne1; omega)
            (by clear * - hAb2' hAc2' hAb2 hBb2' hBc2' hw4 hv4; omega)
      · by_cases hne1 : sb + (Ab + 1) ≠ sc + Ac
        · exact hsolve_pair (Ab + 1) Ac (by clear * -; omega) (by clear * - hAb_lt; omega) le_rfl hAc_le hne1
            (by clear * - hAb2' hAc2' hAb_lt hBb2' hBc2' hw4 hv4; omega)
        · exact hsolve_pair Ab Ac le_rfl hAb_le le_rfl hAc_le (by clear * - hne1; omega) (by
            by_contra hlt
            have hAc_eq : Ac = Bc := by clear * - hAc_lt hAc_le; omega
            have hBb_eq : Bb = Ab + 1 := by clear * - hAb_lt hAb2; omega
            have hd_b : d2 - sb - Ab = w - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
            have hd_c : d2 - sc - Ac = v - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
            have hBc_max : Bc = maxSum Lc kc := by
              rcases hBc_or with h | h; exact h; clear * - h hAc_eq hd_c hv4; omega
            have hBb_max : Bb = maxSum Lb k := by
              rcases hBb_or with h | h; exact h; clear * - h hBb_eq hd_b hw4; omega
            exact hn_tc ⟨by clear * - hd_c hAc_eq hBc_max hcd_hi hv4; omega,
              by clear * - hd_b hBb_eq hBb_max hbd_hi hw4; omega⟩)
  · by_cases hAc_lt : Ac < Bc
    · by_cases hAc2 : Ac + 2 ≤ Bc
      · by_cases hne1 : sb + Ab ≠ sc + (Ac + 1)
        · exact hsolve_pair Ab (Ac + 1) le_rfl hAb_le (by clear * -; omega) (by clear * - hAc2; omega) hne1
            (by clear * - hAb2' hAc2' hAc2 hBb2' hBc2' hw4 hv4; omega)
        · exact hsolve_pair Ab (Ac + 2) le_rfl hAb_le (by clear * -; omega) hAc2 (by clear * - hne1; omega)
            (by clear * - hAb2' hAc2' hAc2 hBb2' hBc2' hw4 hv4; omega)
      · by_cases hne1 : sb + Ab ≠ sc + (Ac + 1)
        · exact hsolve_pair Ab (Ac + 1) le_rfl hAb_le (by clear * -; omega) (by clear * - hAc_lt; omega) hne1
            (by clear * - hAb2' hAc2' hAc_lt hBb2' hBc2' hw4 hv4; omega)
        · exact hsolve_pair Ab Ac le_rfl hAb_le le_rfl hAc_le (by clear * - hne1; omega) (by
            by_contra hlt
            have hAb_eq : Ab = Bb := by clear * - hAb_lt hAb_le; omega
            have hBc_eq : Bc = Ac + 1 := by clear * - hAc_lt hAc2; omega
            have hd_b : d2 - sb - Ab = w - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
            have hd_c : d2 - sc - Ac = v - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
            have hBb_max : Bb = maxSum Lb k := by
              rcases hBb_or with h | h; exact h; clear * - h hAb_eq hd_b hw4; omega
            have hBc_max : Bc = maxSum Lc kc := by
              rcases hBc_or with h | h; exact h; clear * - h hBc_eq hd_c hv4; omega
            exact hn_tb ⟨by clear * - hd_b hAb_eq hBb_max hbd_hi hw4; omega,
              by clear * - hd_c hBc_eq hBc_max hcd_hi hv4; omega⟩)
    · have hAb_eq : Ab = Bb := by clear * - hAb_lt hAb_le; omega
      have hAc_eq : Ac = Bc := by clear * - hAc_lt hAc_le; omega
      by_cases hne : sb + Ab ≠ sc + Ac
      · exact hsolve_pair Ab Ac le_rfl hAb_le le_rfl hAc_le hne (by
          by_contra hlt
          have hd_b : d2 - sb - Ab = w - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
          have hd_c : d2 - sc - Ac = v - 1 := by clear * - hlt hAb2' hAc2' hBb2' hBc2' hAb_le hAc_le hw4 hv4; omega
          have hBb_max : Bb = maxSum Lb k := by
            rcases hBb_or with h | h; exact h; clear * - h hAb_eq hd_b hw4; omega
          have hBc_max : Bc = maxSum Lc kc := by
            rcases hBc_or with h | h; exact h; clear * - h hAc_eq hd_c hv4; omega
          exact hn_tb ⟨by clear * - hd_b hAb_eq hBb_max hbd_hi hw4; omega,
            by clear * - hd_c hAc_eq hBc_max hcd_hi hv4; omega⟩)
      · have hnot_b_lo : d2 ≠ sb + minSum Lb k + 1 := by
          intro h
          have hAb_mn : Ab = minSum Lb k := by clear * - h hAb1 hBb2' hAb_eq; omega
          have hAc_mn : Ac = minSum Lc kc := by
            rcases hAc_or with h1 | h1; exact h1
            clear * - h hne hAb_mn h1 hAc1 hcd_lo hv4; omega
          exact hn1 ⟨h, by clear * - h hne hAb_mn hAc_mn; omega⟩
        have hnot_b_hi : d2 ≠ sb + maxSum Lb k + w - 1 := by
          intro h
          have hAb_mx : Ab = maxSum Lb k := by clear * - h hAb2' hBb1 hAb_eq hw4; omega
          by_cases hct : d2 = sc + maxSum Lc kc + v - 1
          · exact hn_tb ⟨h, by clear * - hct; omega⟩
          · have hAc_mn : Ac = minSum Lc kc := by
              rcases hAc_or with h1 | h1; exact h1
              by_cases h0 : d2 ≤ sc + (v - 1)
              · clear * - h0 h1 hAc1; omega
              · rcases hBc_or with h2 | h2
                · exfalso; exact hct (by clear * - h0 h1 h2 hAc_eq hcd_hi hv4; omega)
                · exfalso; clear * - h0 h1 h2 hAc_eq hv4; omega
            exact hn_be ⟨h, by clear * - hne hAb_mx hAc_mn; omega⟩
        have hmn_eq_b : minSum Lb k = maxSum Lb k := by
          have hAb_mn : Ab = minSum Lb k := by
            rcases hAb_or with h | h; exact h
            by_cases h0 : d2 ≤ sb + (w - 1)
            · clear * - h0 h hAb1; omega
            · rcases hBb_or with h2 | h2
              · exfalso; exact hnot_b_hi (by clear * - h0 h h2 hAb_eq hbd_hi hw4; omega)
              · exfalso; clear * - h0 h h2 hAb_eq hw4; omega
          have hBb_mx : Bb = maxSum Lb k := by
            rcases hBb_or with h | h; exact h
            exfalso; exact hnot_b_lo (by clear * - h hAb_mn hAb_eq hbd_lo; omega)
          clear * - hAb_eq hAb_mn hBb_mx; omega
        have hnot_c_hi : d2 ≠ sc + maxSum Lc kc + v - 1 := by
          intro h
          have hAc_mx : Ac = maxSum Lc kc := by clear * - h hAc2' hBc1 hAc_eq hv4; omega
          have hAb_mn : Ab = minSum Lb k := by clear * - hAb1 hBb1 hAb_eq hmn_eq_b; omega
          exact hn_ce ⟨h, by clear * - hne hAc_mx hAb_mn; omega⟩
        have hAc_mn : Ac = minSum Lc kc := by
          rcases hAc_or with h | h; exact h
          by_cases h0 : d2 ≤ sc + (v - 1)
          · clear * - h0 h hAc1; omega
          · rcases hBc_or with h2 | h2
            · exfalso; exact hnot_c_hi (by clear * - h0 h h2 hAc_eq hcd_hi hv4; omega)
            · exfalso; clear * - h0 h h2 hAc_eq hv4; omega
        have heq_mn : bf.sum + minSum Lb k = cf.sum + minSum Lc kc := by
          rw [← hsb_def, ← hsc_def]
          have hAb_mn : Ab = minSum Lb k := by clear * - hAb1 hBb1 hAb_eq hmn_eq_b; omega
          clear * - hne hAb_mn hAc_mn; omega
        exact h2_c2_fixed_eq_solve hf1 hf2 hs1 hpqs hsb hsc hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwp_s
          hM2 hMy hndvd hbf_M hcf_M hbf_wp hcf_vp hbf_cf_card hwp_in_b hvp_in_c hb_c3 hc_c3 hb_nc hc_nc hsp2
          hb_sum hc_sum hcard hcases hk_le hkc_le hkkc hmn_eq_b heq_mn

/-- Helper for `BOTH_SP1`: at a given `(f1, f2)`, runs `exists_max_below` on `k` over
    `Lb ⊆ {w - 1, w}` and `Lc ⊆ {v - 1, v}` (`maxGapOk 1` on both sides!), returning EITHER a
    realization OR the exact crossing-gap equality `(k, kc)` with `sb + minSum Lb (k + 1) = sc + minSum Lc kc`! -/
private lemma h2_c2_sp1_at_f2 {d f1 f2 s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLb_sp1 : ∀ x ∈ Lb, w - 1 ≤ x ∧ x ≤ w) (hLc_sp1 : ∀ z ∈ Lc, v - 1 ≤ z ∧ z ≤ v)
    (hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = w - 1)
    (hLc_hd : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = v - 1)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwp_s : wp - 3 ≤ s)
    (hw4 : 4 ≤ w)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_c3 : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc_c3 : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = f1 + f2 - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp))
    (hDlo_le : max f2 (max (bf.sum + 1) (cf.sum + 1)) ≤ f2 + s)
    (hok_u_lo : max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (bf.sum + minSum Lb (max 0 (f2 - 3 - Lc.length)) + 1) ≤
      min (f2 + s) (cf.sum + maxSum Lc (f2 - 3 - max 0 (f2 - 3 - Lc.length)) + v - 1))
    (hok_l_hi : max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (cf.sum + minSum Lc (f2 - 3 - min Lb.length (f2 - 3)) + 1) ≤
      min (f2 + s) (bf.sum + maxSum Lb (min Lb.length (f2 - 3)) + w - 1)) :
    (∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z) ∨
    (∃ k, k < min Lb.length (f2 - 3) ∧ 1 ≤ f2 - 3 - k ∧ f2 - 3 - k ≤ Lc.length ∧
      minSum Lb (k + 1) = maxSum Lb k + (w - 1) ∧
      minSum Lc (f2 - 3 - k) = maxSum Lc (f2 - 3 - (k + 1)) + (v - 1) ∧
      bf.sum + minSum Lb (k + 1) = cf.sum + minSum Lc (f2 - 3 - k)) := by
  obtain ⟨sb, hsb_def⟩ : ∃ x, x = bf.sum := ⟨_, rfl⟩
  obtain ⟨sc, hsc_def⟩ : ∃ x, x = cf.sum := ⟨_, rfl⟩
  obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max f2 (max (sb + 1) (sc + 1)) := ⟨_, rfl⟩
  rw [← hsb_def, ← hsc_def, ← hDlo_def] at hDlo_le hok_u_lo hok_l_hi
  have hDlo_b : f2 ≤ Dlo ∧ sb + 1 ≤ Dlo ∧ sc + 1 ≤ Dlo ∧ (Dlo = f2 ∨ Dlo = sb + 1 ∨ Dlo = sc + 1) := by
    rw [hDlo_def]
    refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rcases max_choice f2 (max (sb + 1) (sc + 1)) with h | h
    · exact Or.inl h
    · rcases max_choice (sb + 1) (sc + 1) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have hsb_sc : sb + sc = M + y := by
    rw [hsb_def, hsc_def]
    rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp; omega
  have hgb1 : maxGapOk 1 Lb := fun i hi => by
    have h1 := (hLb_sp1 (Lb[i]'(by omega)) (List.getElem_mem (by omega))).1
    have h2 := (hLb_sp1 (Lb[i + 1]'hi) (List.getElem_mem hi)).2
    clear * - h1 h2; omega
  have hgc1 : maxGapOk 1 Lc := fun i hi => by
    have h1 := (hLc_sp1 (Lc[i]'(by omega)) (List.getElem_mem (by omega))).1
    have h2 := (hLc_sp1 (Lc[i + 1]'hi) (List.getElem_mem hi)).2
    clear * - h1 h2; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => le_trans hM2 (hb_b x hx).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  set klo := max 0 (f2 - 3 - Lc.length)
  set khi := min Lb.length (f2 - 3)
  have hklo_hi : klo ≤ khi := by clear * - hcard hf1 hf2; omega
  let P : ℕ → Prop := fun k =>
    max Dlo (sb + minSum Lb k + 1) ≤ min (f2 + s) (sc + maxSum Lc (f2 - 3 - k) + v - 1)
  rcases exists_max_below (P := P) hklo_hi hok_u_lo with ⟨k, hkl, hkh, hPk, hmax⟩
  set kc := f2 - 3 - k
  have hk_le : k ≤ Lb.length := le_trans hkh (min_le_left _ _)
  have hkc_le : kc ≤ Lc.length := by clear * - hkl; omega
  have hkkc : k + kc = f2 - 3 := by
    have : k ≤ f2 - 3 := le_trans hkh (min_le_right _ _); omega
  have hmn_b_le : minSum Lb k ≤ maxSum Lb k := minSum_le_maxSum hsb hk_le
  have hmn_c_le : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
  have h2mnb : 2 * k ≤ minSum Lb k := minSum_ge_two_mul hLb_ge2 hk_le
  have h2mnc : 2 * kc ≤ minSum Lc kc := minSum_ge_two_mul hLc_ge2 hkc_le
  by_cases hov : max Dlo (max (sb + minSum Lb k + 1) (sc + minSum Lc kc + 1)) ≤
      min (f2 + s) (min (sb + maxSum Lb k + w - 1) (sc + maxSum Lc kc + v - 1))
  · left
    obtain ⟨lo, hlo_def⟩ : ∃ x, x = max Dlo (max (sb + minSum Lb k + 1) (sc + minSum Lc kc + 1)) := ⟨_, rfl⟩
    obtain ⟨hi, hhi_def⟩ : ∃ x, x = min (f2 + s) (min (sb + maxSum Lb k + w - 1) (sc + maxSum Lc kc + v - 1)) := ⟨_, rfl⟩
    rw [← hlo_def, ← hhi_def] at hov
    have hlo_b : Dlo ≤ lo ∧ sb + minSum Lb k + 1 ≤ lo ∧ sc + minSum Lc kc + 1 ≤ lo ∧
        (lo = Dlo ∨ lo = sb + minSum Lb k + 1 ∨ lo = sc + minSum Lc kc + 1) := by
      rw [hlo_def]
      refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
      rcases max_choice Dlo (max (sb + minSum Lb k + 1) (sc + minSum Lc kc + 1)) with h | h
      · exact Or.inl h
      · rcases max_choice (sb + minSum Lb k + 1) (sc + minSum Lc kc + 1) with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    have hhi_b : hi ≤ f2 + s ∧ hi ≤ sb + maxSum Lb k + w - 1 ∧ hi ≤ sc + maxSum Lc kc + v - 1 := by
      rw [hhi_def]; exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have htry_d : ∀ d2, lo ≤ d2 → d2 ≤ hi →
        ¬ (d2 = sb + minSum Lb k + 1 ∧ d2 = sc + minSum Lc kc + 1) →
        ¬ (d2 = sb + maxSum Lb k + w - 1 ∧ sc + maxSum Lc kc + v - 2 ≤ d2) →
        ¬ (d2 = sc + maxSum Lc kc + v - 1 ∧ sb + maxSum Lb k + w - 2 ≤ d2) →
        ¬ (d2 = sb + maxSum Lb k + w - 1 ∧ sb + maxSum Lb k = sc + minSum Lc kc) →
        ¬ (d2 = sc + maxSum Lc kc + v - 1 ∧ sc + maxSum Lc kc = sb + minSum Lb k) →
        ∃ X Y Z : Perm (Fin d),
          fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
          fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
          fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
          X * Y * Z = 1 ∧ Transitive X Y Z := fun d2 hd1 hd2 hn1 hn_tb hn_tc hn_be hn_ce =>
      h2_c2_sp1_try_d hf1 hf2 hs1 hpqs hsb hsc hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwp_s hw4
        hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_wp hcf_vp hbf_cf_card hwp_in_b hvp_in_c
        hb_c3 hc_c3 hb_nc hc_nc hsp2 hb_sum hc_sum hcard hcases hsb_def hsc_def hgb1 hgc1
        hk_le hkc_le hkkc hmn_b_le hmn_c_le (le_trans hDlo_b.1 (le_trans hlo_b.1 hd1))
        (le_trans hd2 hhi_b.1) (le_trans hlo_b.2.1 hd1) (le_trans hlo_b.2.2.1 hd1)
        (le_trans hd2 hhi_b.2.1) (le_trans hd2 hhi_b.2.2) hn1 hn_tb hn_tc hn_be hn_ce
    have hv4 : 4 ≤ v := by clear * - hwp3 hwp_lt_vp hvp_v; omega
    by_cases hlo_bad : lo = sb + minSum Lb k + 1 ∧ lo = sc + minSum Lc kc + 1
    · by_cases hlt : lo < hi
      · exact htry_d (lo + 1) (by clear * -; omega) (by clear * - hlt; omega) (by clear * - hlo_bad; omega)
          (by intro ⟨h1, _⟩; clear * - hlo_bad h1 hmn_b_le hw4; omega)
          (by intro ⟨h1, _⟩; clear * - hlo_bad h1 hmn_c_le hv4; omega)
          (by intro ⟨h1, _⟩; clear * - hlo_bad h1 hmn_b_le hw4; omega)
          (by intro ⟨h1, _⟩; clear * - hlo_bad h1 hmn_c_le hv4; omega)
      · have hlo_hi : lo = hi := by clear * - hov hlt; omega
        have hlo_top : lo = f2 + s := by
          have hhi_or : hi = f2 + s ∨ hi = sb + maxSum Lb k + w - 1 ∨ hi = sc + maxSum Lc kc + v - 1 := by
            rw [hhi_def]
            rcases min_choice (f2 + s) (min (sb + maxSum Lb k + w - 1) (sc + maxSum Lc kc + v - 1)) with h | h
            · exact Or.inl h
            · rcases min_choice (sb + maxSum Lb k + w - 1) (sc + maxSum Lc kc + v - 1) with h' | h'
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          rcases hhi_or with h | h | h
          · clear * - hlo_hi h; omega
          · clear * - hlo_hi h hlo_bad hmn_b_le hw4; omega
          · clear * - hlo_hi h hlo_bad hmn_c_le hv4; omega
        exfalso
        have hcb := minSum_add_maxSum_compl Lb hk_le
        have hcc := minSum_add_maxSum_compl Lc hkc_le
        have h3b1 : 3 * (Lb.length - k) ≤ maxSum Lb (Lb.length - k) := by
          have h3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by have h1 := (hLb_sp1 x hx).1; clear * - h1 hw4; omega
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (Lb.length - k))) (a := 3)
            (fun x hx => h3 x (List.mem_of_mem_drop hx))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
        have h3c1 : 3 * (Lc.length - kc) ≤ maxSum Lc (Lc.length - kc) := by
          have h3 : ∀ z ∈ Lc, 3 ≤ z := fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 hv4; omega
          have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (Lc.length - kc))) (a := 3)
            (fun z hz => h3 z (List.mem_of_mem_drop hz))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
        clear * - hlo_bad hlo_top hcb hcc h3b1 h3c1 hb_sum hc_sum hsb_def hsc_def hcard hkkc hk_le hkc_le hpqs hf1 hf2 hw4 hv4; omega
    · exact htry_d lo le_rfl hov hlo_bad
        (by
          intro ⟨h1, h2⟩
          rcases hlo_b.2.2.2 with h | h | h
          · rcases hDlo_b.2.2.2 with h' | h' | h'
            · clear * - h h' h1 h2 h2mnb h2mnc hmn_b_le hmn_c_le hsb_sc hM2 hMy hkkc hw4 hv4; omega
            · clear * - h h' h1 hw4; omega
            · clear * - h h' h2 hv4; omega
          · clear * - h h1 hmn_b_le hw4; omega
          · clear * - h h2 hmn_c_le hv4; omega)
        (by
          intro ⟨h1, h2⟩
          rcases hlo_b.2.2.2 with h | h | h
          · rcases hDlo_b.2.2.2 with h' | h' | h'
            · clear * - h h' h1 h2 h2mnb h2mnc hmn_b_le hmn_c_le hsb_sc hM2 hMy hkkc hw4 hv4; omega
            · clear * - h h' h2 hw4; omega
            · clear * - h h' h1 hv4; omega
          · clear * - h h2 hmn_b_le hw4; omega
          · clear * - h h1 hmn_c_le hv4; omega)
        (by
          intro ⟨h1, h2⟩
          rcases hlo_b.2.2.2 with h | h | h
          · rcases hDlo_b.2.2.2 with h' | h' | h'
            · clear * - h h' h1 h2 h2mnb h2mnc hmn_b_le hsb_sc hM2 hMy hkkc hw4; omega
            · clear * - h h' h1 hw4; omega
            · clear * - h h' h1 h2 hw4; omega
          · clear * - h h1 hmn_b_le hw4; omega
          · clear * - h h1 h2 hw4; omega)
        (by
          intro ⟨h1, h2⟩
          rcases hlo_b.2.2.2 with h | h | h
          · rcases hDlo_b.2.2.2 with h' | h' | h'
            · clear * - h h' h1 h2 h2mnb h2mnc hmn_c_le hsb_sc hM2 hMy hkkc hv4; omega
            · clear * - h h' h1 h2 hv4; omega
            · clear * - h h' h1 hv4; omega
          · clear * - h h1 h2 hv4; omega
          · clear * - h h1 hmn_c_le hv4; omega)
  · -- Crossing gap!
    right
    have hPk_b : Dlo ≤ f2 + s ∧ Dlo ≤ sc + maxSum Lc kc + v - 1 ∧
        sb + minSum Lb k + 1 ≤ f2 + s ∧ sb + minSum Lb k + 1 ≤ sc + maxSum Lc kc + v - 1 := by
      dsimp only [P] at hPk
      exact ⟨le_trans (le_max_left _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_left _ _) (le_trans hPk (min_le_right _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_left _ _)),
        le_trans (le_max_right _ _) (le_trans hPk (min_le_right _ _))⟩
    have hfail_l : min (f2 + s) (sb + maxSum Lb k + w - 1) < max Dlo (sc + minSum Lc kc + 1) := by
      by_contra hge; have hle' := not_lt.mp hge
      have ha1 : Dlo ≤ sb + maxSum Lb k + w - 1 := le_trans (le_max_left _ _) (le_trans hle' (min_le_right _ _))
      have ha2 : sc + minSum Lc kc + 1 ≤ f2 + s := le_trans (le_max_right _ _) (le_trans hle' (min_le_left _ _))
      have ha3 : sc + minSum Lc kc + 1 ≤ sb + maxSum Lb k + w - 1 :=
        le_trans (le_max_right _ _) (le_trans hle' (min_le_right _ _))
      exact hov (max_le (le_min hPk_b.1 (le_min ha1 hPk_b.2.1))
        (max_le (le_min hPk_b.2.2.1 (le_min (by clear * - hmn_b_le hw4; omega) hPk_b.2.2.2))
          (le_min ha2 (le_min ha3 (by clear * - hmn_c_le hvp_v hwp3 hwp_lt_vp; omega)))))
    have hk_lt : k < khi := by
      by_contra hge; have hkeq : k = khi := by clear * - hge hkh; omega
      dsimp only [kc] at hfail_l
      rw [hkeq] at hfail_l; exact absurd hok_l_hi (not_le_of_gt hfail_l)
    have hfail_u : min (f2 + s) (sc + maxSum Lc (f2 - 3 - (k + 1)) + v - 1) < max Dlo (sb + minSum Lb (k + 1) + 1) :=
      lt_of_not_ge (hmax hk_lt)
    have hkc1 : 1 ≤ kc := by clear * - hk_lt hkkc; omega
    have hgc_b : minSum Lb (k + 1) ≤ maxSum Lb k + (w - 1) := by
      have h := head_golden_crossing hsb (k := k) (by clear * - hk_lt; omega)
      rwa [hLb_hd] at h
    have hgc_c : minSum Lc kc ≤ maxSum Lc (f2 - 3 - (k + 1)) + (v - 1) := by
      have h := h2_minSum_le_maxSum_pred_add_head hsc hkc1 hkc_le
      rw [hLc_hd, show kc - 1 = f2 - 3 - (k + 1) by clear * - hkkc hkc1; omega] at h
      exact h
    have hDlo_not_b : sb + minSum Lb (k + 1) + 1 ≥ Dlo := by
      by_contra hlt_d
      have hDlo_gt : sc + maxSum Lc (f2 - 3 - (k + 1)) + v - 1 < Dlo := by clear * - hfail_u hlt_d hDlo_le; omega
      rcases hDlo_b.2.2.2 with h | h | h
      · have h2b : 2 * (k + 1) ≤ minSum Lb (k + 1) := minSum_ge_two_mul hLb_ge2 (by clear * - hk_lt; omega)
        have h2c : 2 * (f2 - 3 - (k + 1)) ≤ maxSum Lc (f2 - 3 - (k + 1)) :=
          maxSum_ge_two_mul hLc_ge2 (by clear * - hkc_le hkkc hkc1; omega)
        clear * - h hlt_d hDlo_gt h2b h2c hsb_sc hM2 hMy hkkc hkc1 hw4 hvp_v hwp3 hwp_lt_vp; omega
      · clear * - h hlt_d; omega
      · clear * - h hDlo_gt hvp_v hwp3 hwp_lt_vp; omega
    have hDlo_not_c : sc + minSum Lc kc + 1 ≥ Dlo := by
      by_contra hlt_d
      have hDlo_gt : sb + maxSum Lb k + w - 1 < Dlo := by clear * - hfail_l hlt_d hDlo_le; omega
      rcases hDlo_b.2.2.2 with h | h | h
      · clear * - h hlt_d hDlo_gt h2mnb h2mnc hmn_b_le hsb_sc hM2 hMy hkkc hw4; omega
      · clear * - h hDlo_gt hw4; omega
      · clear * - h hlt_d; omega
    by_cases hhi_not_b : sb + minSum Lb (k + 1) + 1 ≤ f2 + s
    · have hhi_not_c : sc + minSum Lc kc + 1 ≤ f2 + s := by
        by_contra hgt
        have hcc1 := minSum_add_maxSum_compl Lc hkc_le
        have h3c : 3 * (Lc.length - kc) ≤ maxSum Lc (Lc.length - kc) := by
          have h3 : ∀ z ∈ Lc, 3 ≤ z := fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 hvp_v hwp3 hwp_lt_vp; omega
          have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (Lc.length - kc))) (a := 3)
            (fun z hz => h3 z (List.mem_of_mem_drop hz))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
        have hc1_le : maxSum Lc (Lc.length - kc) + v ≤ f1 := by
          clear * - hgt hcc1 hc_sum hsc_def hpqs; omega
        have hcb1 := minSum_add_maxSum_compl Lb (k := k + 1) (by clear * - hk_lt; omega)
        have h3b : 3 * (Lb.length - (k + 1)) ≤ maxSum Lb (Lb.length - (k + 1)) := by
          have h3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by have h1 := (hLb_sp1 x hx).1; clear * - h1 hw4; omega
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (Lb.length - (k + 1)))) (a := 3)
            (fun x hx => h3 x (List.mem_of_mem_drop hx))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
        have hb1_le : maxSum Lb (Lb.length - (k + 1)) + w ≤ f1 + 1 := by
          have hfail_u' : sc + maxSum Lc (f2 - 3 - (k + 1)) + v - 1 < sb + minSum Lb (k + 1) + 1 := by
            clear * - hfail_u hhi_not_b hDlo_not_b; omega
          clear * - hfail_u' hgc_c hgt hcb1 hb_sum hsb_def hpqs; omega
        have hrem_sum : (Lb.length - (k + 1)) + (Lc.length - kc) = f1 - 4 := by
          clear * - hcard hk_lt hkc_le hkkc hf1; omega
        have hf1_4 : f1 = 4 := by
          clear * - hb1_le hc1_le h3b h3c hrem_sum hw4 hvp_v hwp3 hwp_lt_vp hf1; omega
        have hk_end : k + 1 = Lb.length := by clear * - hrem_sum hf1_4 hk_lt; omega
        have hkc_end : kc = Lc.length := by clear * - hrem_sum hf1_4 hkc_le; omega
        have hmc_full : minSum Lc kc = Lc.sum := by rw [hkc_end]; simp [minSum]
        have hveq4 : v = 4 := by clear * - hc1_le hf1_4 hvp_v hwp3 hwp_lt_vp; omega
        have hweq4 : w = 4 ∨ w = 5 := by clear * - hb1_le hf1_4 hw4; omega
        have hmx_c_prev : maxSum Lc (f2 - 3 - (k + 1)) + (v - 1) = Lc.sum := by
          have h1 := minSum_add_maxSum_compl Lc (k := 1) (List.length_pos_of_ne_nil hLc_ne)
          have htake1 : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
            cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
          have hmn1 : minSum Lc 1 = v - 1 := by simp [minSum, htake1, hLc_hd]
          rw [show Lc.length - 1 = f2 - 3 - (k + 1) by clear * - hkc_end hkkc hkc1; omega, hmn1] at h1; clear * - h1; omega
        have hmn_b_full : minSum Lb (k + 1) = Lb.sum := by rw [hk_end]; simp [minSum]
        clear * - hfail_u hhi_not_b hDlo_not_b hmx_c_prev hmn_b_full hb_sum hc_sum hsb_def hsc_def hpqs hf1_4 hveq4 hweq4; omega
      have hu_strict : sc + maxSum Lc (f2 - 3 - (k + 1)) + v - 1 < sb + minSum Lb (k + 1) + 1 := by
        clear * - hfail_u hhi_not_b hDlo_not_b; omega
      have hl_strict : sb + maxSum Lb k + w - 1 < sc + minSum Lc kc + 1 := by
        clear * - hfail_l hhi_not_c hDlo_not_c; omega
      dsimp only [kc] at hl_strict hgc_c
      refine ⟨k, hk_lt, hkc1, hkc_le, ?_, ?_, ?_⟩
      · clear * - hu_strict hl_strict hgc_b hgc_c hw4 hvp_v hwp3 hwp_lt_vp; omega
      · clear * - hu_strict hl_strict hgc_b hgc_c hw4 hvp_v hwp3 hwp_lt_vp; omega
      · rw [← hsb_def, ← hsc_def]; clear * - hu_strict hl_strict hgc_b hgc_c hw4 hvp_v hwp3 hwp_lt_vp; omega
    · have hgt : f2 + s < sb + minSum Lb (k + 1) + 1 := by clear * - hhi_not_b; omega
      have hcb1 := minSum_add_maxSum_compl Lb (k := k + 1) (by clear * - hk_lt; omega)
      have hcc1 := minSum_add_maxSum_compl Lc hkc_le
      have h3b : 3 * (Lb.length - (k + 1)) ≤ maxSum Lb (Lb.length - (k + 1)) := by
        have h3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by have h1 := (hLb_sp1 x hx).1; clear * - h1 hw4; omega
        have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (Lb.length - (k + 1)))) (a := 3)
          (fun x hx => h3 x (List.mem_of_mem_drop hx))
        simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
      have h3c : 3 * (Lc.length - kc) ≤ maxSum Lc (Lc.length - kc) := by
        have h3 : ∀ z ∈ Lc, 3 ≤ z := fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 hvp_v hwp3 hwp_lt_vp; omega
        have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (Lc.length - kc))) (a := 3)
          (fun z hz => h3 z (List.mem_of_mem_drop hz))
        simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1; omega
      have hb1_le : maxSum Lb (Lb.length - (k + 1)) + w ≤ f1 := by
        clear * - hgt hcb1 hb_sum hsb_def hpqs; omega
      have hfail_l' : min (f2 + s) (sb + maxSum Lb k + w - 1) < sc + minSum Lc kc + 1 := by
        clear * - hfail_l hDlo_not_c; omega
      have hc1_le : maxSum Lc (Lc.length - kc) + v ≤ f1 + 1 := by
        have h1 : sb + maxSum Lb k + w - 1 < sc + minSum Lc kc + 1 ∨ f2 + s < sc + minSum Lc kc + 1 := by
          clear * - hfail_l'; omega
        rcases h1 with h1 | h1
        · clear * - h1 hgc_b hgt hcc1 hc_sum hsc_def hpqs; omega
        · clear * - h1 hcc1 hc_sum hsc_def hpqs; omega
      have hrem_sum : (Lb.length - (k + 1)) + (Lc.length - kc) = f1 - 4 := by
        clear * - hcard hk_lt hkc_le hkkc hf1; omega
      have hf1_4 : f1 = 4 := by
        clear * - hb1_le hc1_le h3b h3c hrem_sum hw4 hvp_v hwp3 hwp_lt_vp hf1; omega
      have hk_end : k + 1 = Lb.length := by clear * - hrem_sum hf1_4 hk_lt; omega
      have hkc_end : kc = Lc.length := by clear * - hrem_sum hf1_4 hkc_le; omega
      have hmn_full : minSum Lb (k + 1) = Lb.sum := by rw [hk_end]; simp [minSum]
      have hmx_prev : maxSum Lb k + (w - 1) = Lb.sum := by
        have h1 := minSum_add_maxSum_compl Lb (k := 1) (List.length_pos_of_ne_nil hLb_ne)
        have htake1 : Lb.take 1 = [Lb[0]'(List.length_pos_of_ne_nil hLb_ne)] := by
          cases Lb with | nil => exact absurd rfl hLb_ne | cons a t => rfl
        have hmn1 : minSum Lb 1 = w - 1 := by simp [minSum, htake1, hLb_hd]
        rw [show Lb.length - 1 = k by clear * - hk_end; omega, hmn1] at h1; clear * - h1; omega
      have hmc_full : minSum Lc kc = Lc.sum := by rw [hkc_end]; simp [minSum]
      have hmx_c_prev : maxSum Lc (f2 - 3 - (k + 1)) + (v - 1) = Lc.sum := by
        have h1 := minSum_add_maxSum_compl Lc (k := 1) (List.length_pos_of_ne_nil hLc_ne)
        have htake1 : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
          cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
        have hmn1 : minSum Lc 1 = v - 1 := by simp [minSum, htake1, hLc_hd]
        rw [show Lc.length - 1 = f2 - 3 - (k + 1) by clear * - hkc_end hkkc hkc1; omega, hmn1] at h1; clear * - h1; omega
      have hweq4 : w = 4 := by clear * - hb1_le hf1_4 hw4; omega
      have hveq4 : v = 4 := by
        have hveq45 : v = 4 ∨ v = 5 := by clear * - hc1_le hf1_4 hvp_v hwp3 hwp_lt_vp; omega
        rcases hveq45 with h4 | h5
        · exact h4
        · exfalso; clear * - hfail_l' hmx_prev hmc_full hb_sum hc_sum hsb_def hsc_def hpqs hf1_4 hweq4 h5; omega
      dsimp only [kc] at hmc_full
      refine ⟨k, hk_lt, hkc1, hkc_le, ?_, ?_, ?_⟩
      · clear * - hmn_full hmx_prev; omega
      · clear * - hmc_full hmx_c_prev; omega
      · clear * - hmn_full hmc_full hb_sum hc_sum hweq4 hveq4; omega

/-- Option B for `BOTH_SP1` crossing gap (`sb + minSum Lb (k + 1) = sc + minSum Lc kc`, `2 ≤ kc`):
    removes `x0 = w - 1` from `Lb.take (k + 1)` and `y1 = v - 1, y0` (`x0 < y0`) from `Lc.take kc`,
    keeping `bf + cf = {M, y}` untouched on Side 2 (`sB_wb - sC_wb = v - 2`, `w2 = 1, v2 = v - 1`)! -/
private lemma h2_c2_sp1_optB {d f1 f2 s M y w v x0 y0 y1 : ℕ}
    {bf cf b1 b2_l c1 c2_l : Multiset ℕ}
    (hf1 : 4 ≤ f1) (hf2 : 4 ≤ f2) (hs1 : 1 ≤ s) (hpqs : f1 + f2 + s = d)
    (hw4 : 4 ≤ w) (hv4 : 4 ≤ v)
    (hx0 : x0 = w - 1) (hy1 : y1 = v - 1) (hx0_lt : x0 < y0) (_hy0_le : y0 ≤ v) (ht_s : x0 - 3 ≤ s)
    (hM2 : 2 ≤ M) (hndvd : ¬ M ∣ y) (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ u ∈ bf, M ≤ u) (hcf_M : ∀ u ∈ cf, M ≤ u)
    (hb1_M : ∀ u ∈ b1, M ≤ u) (hb2_M : ∀ u ∈ b2_l, M ≤ u)
    (hc1_M : ∀ u ∈ c1, M ≤ u) (hc2_M : ∀ u ∈ c2_l, M ≤ u)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hcard2 : b2_l.card + c2_l.card = f2 - 2) (hcard1 : b1.card + c1.card = f1 - 4)
    (hx0_in : x0 ∈ b2_l) (hy1_in : y1 ∈ c2_l) (hy0_in : y0 ∈ c2_l.erase y1)
    (heq : bf.sum + b2_l.sum = cf.sum + c2_l.sum)
    (hb_sum : bf.sum + b1.sum + b2_l.sum + w = d) (hc_sum : cf.sum + c1.sum + c2_l.sum + v = d) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (b1 + b2_l)) ∧
      fullCycleType Z = v ::ₘ (cf + (c1 + c2_l)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set b2' := b2_l.erase x0
  set c2_1 := c2_l.erase y1
  set c2' := c2_1.erase y0
  set ex := y0 - x0 + 1
  have hb2_eq : b2_l = x0 ::ₘ b2' := (Multiset.cons_erase hx0_in).symm
  have hc2_eq1 : c2_l = y1 ::ₘ c2_1 := (Multiset.cons_erase hy1_in).symm
  have hc2_eq2 : c2_1 = y0 ::ₘ c2' := (Multiset.cons_erase hy0_in).symm
  have hb2'_c : b2'.card + 1 = b2_l.card := by
    have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
  have hc2'_c : c2'.card + 2 = c2_l.card := by
    have h1 := congrArg Multiset.card hc2_eq1; have h2 := congrArg Multiset.card hc2_eq2
    simp only [Multiset.card_cons] at h1 h2; omega
  have hb2'_s : b2'.sum + x0 = b2_l.sum := by
    have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
  have hc2'_s : c2'.sum + y0 + y1 = c2_l.sum := by
    have h1 := congrArg Multiset.sum hc2_eq1; have h2 := congrArg Multiset.sum hc2_eq2
    simp only [Multiset.sum_cons] at h1 h2; omega
  have hb2'_M : ∀ u ∈ b2', M ≤ u := fun u hu => hb2_M u (hb2_eq ▸ Multiset.mem_cons_of_mem hu)
  have hc2'_M : ∀ u ∈ c2', M ≤ u := fun u hu =>
    hc2_M u (hc2_eq1 ▸ Multiset.mem_cons_of_mem (hc2_eq2 ▸ Multiset.mem_cons_of_mem hu))
  have h2b2' : 2 * (bf + b2').card ≤ (bf + b2').sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2; exact le_trans hM2 (hbf_M u h1); exact le_trans hM2 (hb2'_M u h2))
  have h2c2' : 2 * (cf + c2').card ≤ (cf + c2').sum := h2_ms_ge_sum (fun u hu => by
    rcases Multiset.mem_add.mp hu with h1 | h2; exact le_trans hM2 (hcf_M u h1); exact le_trans hM2 (hc2'_M u h2))
  have h2b1 : 2 * b1.card ≤ b1.sum := h2_ms_ge_sum (fun u hu => le_trans hM2 (hb1_M u hu))
  have h2c1 : 2 * c1.card ≤ c1.sum := h2_ms_ge_sum (fun u hu => le_trans hM2 (hc1_M u hu))
  set d2 := bf.sum + b2'.sum + 1
  have hdiff : cf.sum + (ex + c2'.sum) + (v - 1) = d2 := by
    dsimp only [d2, ex]; clear * - hb2'_s hc2'_s heq hx0 hy1 hx0_lt hw4 hv4; omega
  have hd2_lo : f2 - 1 ≤ d2 := by
    simp only [Multiset.card_add, Multiset.sum_add] at h2b2' h2c2'
    dsimp only [d2, ex] at hdiff ⊢
    clear * - h2b2' h2c2' hdiff hb2'_c hc2'_c hbf_cf_card hcard2 hx0_lt hv4 hf2; omega
  have hd2_hi : d2 ≤ f2 - 1 + (s - (x0 - 3)) := by
    dsimp only [d2]
    clear * - hb2'_s hb_sum hc_sum heq h2b1 h2c1 hcard1 hx0 hw4 hv4 hpqs ht_s hf1 hf2; omega
  have h2g : 2 * ((bf + b2') + (ex ::ₘ (cf + c2'))).gcd ≤ M := by
    apply h2_two_mul_gcd_le_of_nondiv hM2 _ _ hndvd
    · rcases Multiset.mem_add.mp hM_in with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h2))))
    · rcases Multiset.mem_add.mp hy_in with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h2))))
  have ht2 : HasR1Edge d2 (f2 - 1) (1 ::ₘ (bf + b2')) ((v - 1) ::ₘ ex ::ₘ (cf + c2')) 1 (v - 1) := by
    set g := ((bf + b2') + (ex ::ₘ (cf + c2'))).gcd
    have h2g_M : 2 * g ≤ M := h2g
    have hgb : M * (bf + b2').card ≤ (bf + b2').sum := h2_ms_ge_sum (fun u hu => by
      rcases Multiset.mem_add.mp hu with h1 | h2; exact hbf_M u h1; exact hb2'_M u h2)
    have hgc : M * (cf + c2').card ≤ (cf + c2').sum := h2_ms_ge_sum (fun u hu => by
      rcases Multiset.mem_add.mp hu with h1 | h2; exact hcf_M u h1; exact hc2'_M u h2)
    have hg_ex : g ≤ ex := Nat.le_of_dvd (by dsimp only [ex]; omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _))))
    have hmul : 2 * (g * ((bf + b2').card + (cf + c2').card)) ≤ M * ((bf + b2').card + (cf + c2').card) := by
      calc 2 * (g * ((bf + b2').card + (cf + c2').card))
          = (2 * g) * ((bf + b2').card + (cf + c2').card) := by ring
        _ ≤ M * ((bf + b2').card + (cf + c2').card) := Nat.mul_le_mul_right _ h2g_M
    have hsum_ge : M * ((bf + b2').card + (cf + c2').card) ≤ (bf + b2').sum + (cf + c2').sum := by
      rw [Nat.mul_add]; omega
    have h2g_card : 2 * (g * ((bf + b2').card + (ex ::ₘ (cf + c2')).card)) ≤
        (bf + b2').sum + (ex ::ₘ (cf + c2')).sum + g := by
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have h1 : 2 * (g * ((bf + b2').card + ((cf + c2').card + 1))) =
          2 * (g * ((bf + b2').card + (cf + c2').card)) + 2 * g := by ring
      omega
    have hgcd_le : g * ((bf + b2').card + (ex ::ₘ (cf + c2')).card) ≤
        max (bf + b2').sum (ex ::ₘ (cf + c2')).sum := by
      have hsB_gt : (ex ::ₘ (cf + c2')).sum < (bf + b2').sum := by
        simp only [Multiset.sum_cons, Multiset.sum_add]
        dsimp only [d2] at hdiff; clear * - hdiff hv4; omega
      rw [max_eq_left (le_of_lt hsB_gt)]
      have hg_dvd_b : g ∣ (bf + b2').sum :=
        Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
      have hg_dvd_c : g ∣ (ex ::ₘ (cf + c2')).sum :=
        Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu)))
      rcases hg_dvd_b with ⟨A, hA⟩; rcases hg_dvd_c with ⟨B, hB⟩
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Multiset.gcd_dvd
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _)))) (by dsimp only [ex]; omega)
      have hB_lt_A : B < A := by nlinarith only [hA, hB, hsB_gt, hg_pos]
      have h2tot : g * (2 * ((bf + b2').card + (ex ::ₘ (cf + c2')).card)) ≤ g * (A + B + 1) := by
        have h1 : g * (2 * ((bf + b2').card + (ex ::ₘ (cf + c2')).card)) =
            2 * (g * ((bf + b2').card + (ex ::ₘ (cf + c2')).card)) := by ring
        have h2 : g * (A + B + 1) = g * A + g * B + g := by ring
        rw [h1, h2, ← hA, ← hB]; exact h2g_card
      have h2le : 2 * ((bf + b2').card + (ex ::ₘ (cf + c2')).card) ≤ A + B + 1 :=
        Nat.le_of_mul_le_mul_left h2tot hg_pos
      have hle_A : (bf + b2').card + (ex ::ₘ (cf + c2')).card ≤ A := by omega
      rw [hA]; exact Nat.mul_le_mul_left g hle_A
    have hr := hasR1Edge_h0_of_h3_ne (d := d2) (w := 1) (v := v - 1)
      (br := bf + b2') (cr := ex ::ₘ (cf + c2')) le_rfl (by omega) (by omega)
      (fun u hu => by rcases Multiset.mem_add.mp hu with h1 | h2; exact le_trans hM2 (hbf_M u h1); exact le_trans hM2 (hb2'_M u h2))
      (fun u hu => by
        rcases Multiset.mem_cons.mp hu with rfl | hu'; dsimp only [ex]; omega
        rcases Multiset.mem_add.mp hu' with h1 | h2; exact le_trans hM2 (hcf_M u h1); exact le_trans hM2 (hc2'_M u h2))
      (by simp only [Multiset.sum_add, d2]; omega)
      (by simp only [Multiset.sum_cons, Multiset.sum_add]; clear * - hdiff; omega) hgcd_le
    rwa [show (bf + b2').card + (ex ::ₘ (cf + c2')).card + 1 = f2 - 1 by
      simp only [Multiset.card_cons, Multiset.card_add]; clear * - hbf_cf_card hb2'_c hc2'_c hcard2 hf2; omega] at hr
  have hgl := h2_opWB_glue (d := d) (f1 := f1) (f2 := f2) (s := s) (x0 := x0) (y0 := y0)
    (w := w) (v := v) (w1 := w - 1) (w2 := 1) (v1 := 1) (v2 := v - 1) (d2 := d2)
    (b1 := b1) (b2 := bf + b2') (c1 := y1 ::ₘ c1) (c2 := cf + c2')
    hf1 hf2 hs1 hpqs (by omega) (by omega) ht_s hd2_lo hd2_hi
    (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
    (fun u hu => by have := hb1_M u hu; omega)
    (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; omega; have := hc1_M u hu'; omega)
    (by dsimp only [d2]; clear * - hb_sum hb2'_s hx0 hw4; omega)
    (by simp only [Multiset.sum_cons, d2]; clear * - hc_sum hb2'_s heq hx0 hy1 hw4 hv4; omega)
    (by simp only [Multiset.card_cons]; omega) ht2
  refine h2_real_cast rfl rfl ?_ ?_ hgl
  · conv_rhs => rw [hb2_eq]
    simp only [← Multiset.singleton_add]; ac_rfl
  · conv_rhs => rw [hc2_eq1, hc2_eq2]
    simp only [← Multiset.singleton_add]; ac_rfl

/-- Complete `BOTH_SP1` solver (`Lb ⊆ {w - 1, w}`, `Lc ⊆ {v - 1, v}`, `Lb[0] = w - 1`, `Lc[0] = v - 1`):
    calls `h2_c2_sp1_at_f2` at `f2 = p` and (when crossing gap has `kc = 1`) at `f2 = q`,
    closing any `kc ≥ 2` crossing gap via `h2_c2_sp1_optB` and proving double `kc = 1` impossible! -/
private lemma h2_c2_sp1 {d p q s M y wp vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLb_sp1 : ∀ x ∈ Lb, w - 1 ≤ x ∧ x ≤ w) (hLc_sp1 : ∀ z ∈ Lc, v - 1 ≤ z ∧ z ≤ v)
    (hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = w - 1)
    (hLc_hd : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = v - 1)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwp_s : wp - 3 ≤ s)
    (hw4 : 4 ≤ w)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_c3 : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc_c3 : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp))
    (hbf0_M : bf = 0 → ∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x)
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos)) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hv4 : 4 ≤ v := by clear * - hwp3 hwp_lt_vp hvp_v; omega
  have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by have h1 := (hLb_sp1 x hx).1; clear * - h1 hw4; omega
  have hLc_ge3 : ∀ z ∈ Lc, 3 ≤ z := fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 hv4; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => by have h1 := hLb_ge3 x hx; clear * - h1; omega
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => by have h1 := hLc_ge3 z hz; clear * - h1; omega
  have h3Lb : 3 * Lb.length ≤ Lb.sum := by
    have h1 := list_length_mul_le_sum (L := Lb) (a := 3) hLb_ge3; clear * - h1; omega
  have h3Lc : 3 * Lc.length ≤ Lc.sum := by
    have h1 := list_length_mul_le_sum (L := Lc) (a := 3) hLc_ge3; clear * - h1; omega
  have hsp1_bounds : ∀ f1 f2 : ℕ, 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      Lb.length + Lc.length = f1 + f2 - 6 →
      bf.sum + 1 ≤ f2 + s → cf.sum + 1 ≤ f2 + s →
      (f2 - 3 ≤ Lb.length → cf.sum + 1 ≤ bf.sum + maxSum Lb (f2 - 3) + w - 1) →
      max f2 (max (bf.sum + 1) (cf.sum + 1)) ≤ f2 + s ∧
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (bf.sum + minSum Lb (max 0 (f2 - 3 - Lc.length)) + 1) ≤
        min (f2 + s) (cf.sum + maxSum Lc (f2 - 3 - max 0 (f2 - 3 - Lc.length)) + v - 1) ∧
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (cf.sum + minSum Lc (f2 - 3 - min Lb.length (f2 - 3)) + 1) ≤
        min (f2 + s) (bf.sum + maxSum Lb (min Lb.length (f2 - 3)) + w - 1) := by
    intro f1 f2 hf1 hf2 hpqs' hcd' hsb_hi hsc_hi hcf_le_in
    obtain ⟨Dlo, hDlo_def⟩ : ∃ x, x = max f2 (max (bf.sum + 1) (cf.sum + 1)) := ⟨_, rfl⟩
    rw [← hDlo_def]
    have hDlo_le : Dlo ≤ f2 + s := by rw [hDlo_def]; exact max_le (by clear * - hs1; omega) (max_le hsb_hi hsc_hi)
    have hDlo_b : f2 ≤ Dlo ∧ bf.sum + 1 ≤ Dlo ∧ cf.sum + 1 ≤ Dlo ∧ (Dlo = f2 ∨ Dlo = bf.sum + 1 ∨ Dlo = cf.sum + 1) := by
      rw [hDlo_def]; exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _), by clear * -; omega⟩
    have hsb_sc : bf.sum + cf.sum = M + y := by
      rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp; omega
    refine ⟨hDlo_le, ?_, ?_⟩
    · by_cases hkc : f2 - 3 ≤ Lc.length
      · have hk0 : max 0 (f2 - 3 - Lc.length) = 0 := by clear * - hkc; omega
        rw [hk0, Nat.sub_zero]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
        have h3mx : 3 * (f2 - 3) ≤ maxSum Lc (f2 - 3) := by
          have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (f2 - 3))) (a := 3)
            (fun z hz => hLc_ge3 z (List.mem_of_mem_drop hz))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1 hkc; omega
        have hbf_le : bf.sum + 1 ≤ cf.sum + maxSum Lc (f2 - 3) + v - 1 := by
          rcases hcases with ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, _⟩ | ⟨hbf, hcf, hyw⟩ | ⟨hbf, hcf, _⟩
          · have h1 : bf.sum = M + y := by simp [hbf]
            have h2 : cf.sum = 0 := by simp [hcf]
            have hv1_mx : v - 1 ≤ maxSum Lc (f2 - 3) := by
              have hle1 : 1 ≤ f2 - 3 := by clear * - hf2; omega
              have h1' := maxSum_mono Lc hle1
              have h2' : v - 1 ≤ maxSum Lc 1 := by
                have hne : Lc.drop (Lc.length - 1) ≠ [] := by intro h; have h1'' := congrArg List.length h; simp at h1''; have hpos := List.length_pos_of_ne_nil hLc_ne; clear * - h1'' hpos; omega
                rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
                have hz1 := (hLc_sp1 z (List.mem_of_mem_drop hz)).1
                have hlen1 : (Lc.drop (Lc.length - 1)).length = 1 := by simp; have hpos := List.length_pos_of_ne_nil hLc_ne; clear * - hpos; omega
                rcases List.length_eq_one_iff.mp hlen1 with ⟨u, hu⟩
                rw [hu] at hz; simp at hz; subst hz; simp [maxSum, hu]; clear * - hz1; omega
              clear * - h1' h2'; omega
            clear * - h1 h2 hyw hMy hwp_lt_vp hvp_v hv1_mx hwp_w hw4 hv4; omega
          · have h1 : bf.sum = M := by simp [hbf]
            have h2 : cf.sum = y := by simp [hcf]
            clear * - h1 h2 hMy hv4; omega
          · have h1 : bf.sum = y := by simp [hbf]
            have h2 : cf.sum = M := by simp [hcf]
            clear * - h1 h2 hyw hwp_lt_vp hvp_v h3mx hf2; omega
          · have h1 : bf.sum = 0 := by simp [hbf]
            clear * - h1 hv4; omega
        exact max_le (le_min hDlo_le (by
          rcases hDlo_b.2.2.2 with h | h | h <;> (clear * - h h3mx hbf_le hv4 hf2; omega)))
          (le_min hsb_hi hbf_le)
      · have hk_eq : max 0 (f2 - 3 - Lc.length) = f2 - 3 - Lc.length := by clear * - hkc; omega
        have hkc_eq : f2 - 3 - max 0 (f2 - 3 - Lc.length) = Lc.length := by clear * - hkc; omega
        rw [hkc_eq, hk_eq, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]]
        have hcb := minSum_add_maxSum_compl Lb (k := f2 - 3 - Lc.length) (by clear * - hcd' hf1 hf2 hkc; omega)
        have hrem : Lb.length - (f2 - 3 - Lc.length) = f1 - 3 := by clear * - hcd' hf1 hf2 hkc; omega
        have h3b' : 3 * (f1 - 3) ≤ maxSum Lb (Lb.length - (f2 - 3 - Lc.length)) := by
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (Lb.length - (f2 - 3 - Lc.length)))) (a := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1 hrem hcd' hf1 hf2 hkc; omega
        exact max_le (le_min hDlo_le (by clear * - hDlo_le hc_sum hpqs' hf1 hv4; omega))
          (le_min (by clear * - hcb h3b' hb_sum hpqs' hw4 hf1; omega)
            (by clear * - hcb h3b' hb_sum hc_sum hw4 hv4 hf1; omega))
    · by_cases hkb : f2 - 3 ≤ Lb.length
      · have hk_eq : min Lb.length (f2 - 3) = f2 - 3 := min_eq_right hkb
        rw [hk_eq, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
        have h3mx : 3 * (f2 - 3) ≤ maxSum Lb (f2 - 3) := by
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (f2 - 3))) (a := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1 hkb; omega
        have hcf_le : cf.sum + 1 ≤ bf.sum + maxSum Lb (f2 - 3) + w - 1 := hcf_le_in hkb
        exact max_le (le_min hDlo_le (by
          rcases hDlo_b.2.2.2 with h | h | h <;> (clear * - h h3mx hcf_le hw4 hf2; omega)))
          (le_min hsc_hi hcf_le)
      · have hk_eq : min Lb.length (f2 - 3) = Lb.length := min_eq_left (by clear * - hkb; omega)
        rw [hk_eq, show maxSum Lb Lb.length = Lb.sum by simp [maxSum]]
        have hcc := minSum_add_maxSum_compl Lc (k := f2 - 3 - Lb.length) (by clear * - hcd' hf1 hf2 hkb; omega)
        have hrem : Lc.length - (f2 - 3 - Lb.length) = f1 - 3 := by clear * - hcd' hf1 hf2 hkb; omega
        have h3c' : 3 * (f1 - 3) ≤ maxSum Lc (Lc.length - (f2 - 3 - Lb.length)) := by
          have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (Lc.length - (f2 - 3 - Lb.length)))) (a := 3)
            (fun z hz => hLc_ge3 z (List.mem_of_mem_drop hz))
          simp only [maxSum, List.length_drop] at h1 ⊢; clear * - h1 hrem hcd' hf1 hf2 hkb; omega
        exact max_le (le_min hDlo_le (by clear * - hDlo_le hb_sum hpqs' hf1 hw4; omega))
          (le_min (by clear * - hcc h3c' hc_sum hpqs' hv4 hf1; omega)
            (by clear * - hcc h3c' hb_sum hc_sum hw4 hv4 hf1; omega))
  -- Helper: solve a crossing gap (k, kc) at (f1, f2) when 2 ≤ kc (w ≤ v) or 2 ≤ k + 1 (v < w)!
  have hsolve_gap_ge2 : ∀ (f1 f2 k : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      Lb.length + Lc.length = f1 + f2 - 6 →
      k < min Lb.length (f2 - 3) → 1 ≤ f2 - 3 - k → f2 - 3 - k ≤ Lc.length →
      minSum Lb (k + 1) = maxSum Lb k + (w - 1) →
      minSum Lc (f2 - 3 - k) = maxSum Lc (f2 - 3 - (k + 1)) + (v - 1) →
      bf.sum + minSum Lb (k + 1) = cf.sum + minSum Lc (f2 - 3 - k) →
      (w ≤ v ∧ 2 ≤ f2 - 3 - k) ∨ (v < w ∧ 2 ≤ k + 1) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z := by
    intro f1 f2 k hf1 hf2 hpqs' hcd' hk_lt hkc1 hkc_le hmb hmc heq hside
    set kc := f2 - 3 - k
    have hk_le : k + 1 ≤ Lb.length := by have h1 := lt_of_lt_of_le hk_lt (min_le_left _ _); clear * - h1; omega
    have hk_le_f2 : k + 1 ≤ f2 - 3 := by have h1 := lt_of_lt_of_le hk_lt (min_le_right _ _); clear * - h1; omega
    rcases h2_minSum_split Lb (k := k + 1) hk_le with ⟨b1, b2_l, hspb, hb2c, hb2s⟩
    rcases h2_minSum_split Lc (k := kc) hkc_le with ⟨c1, c2_l, hspc, hc2c, hc2s⟩
    have hb_s_tot : bf.sum + b1.sum + b2_l.sum + w = d := by
      have h1 := congrArg Multiset.sum hspb; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hb_sum; omega
    have hc_s_tot : cf.sum + c1.sum + c2_l.sum + v = d := by
      have h1 := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hc_sum; omega
    have hcard1 : b1.card + c1.card = f1 - 4 := by
      have h1 := congrArg Multiset.card hspb; have h2 := congrArg Multiset.card hspc
      simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; clear * - h1 h2 hb2c hc2c hcd' hk_le_f2 hf1 hf2; omega
    have hb2_M : ∀ u ∈ b2_l, M ≤ u := fun u hu => (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hu)))).1
    have hb1_M : ∀ u ∈ b1, M ≤ u := fun u hu => (hb_b u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
    have hc2_M : ∀ u ∈ c2_l, M ≤ u := fun u hu => (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))).1
    have hc1_M : ∀ u ∈ c1, M ≤ u := fun u hu => (hc_b u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))).1
    have hw1_in_b2 : w - 1 ∈ b2_l := by
      by_contra hno
      have hallw : ∀ u ∈ b2_l, u = w := fun u hu => by
        have h1 := hLb_sp1 u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hu)))
        have h2 : u ≠ w - 1 := fun h => hno (h ▸ hu); clear * - h1 h2 hw4; omega
      have hs_eq : b2_l.sum = (k + 1) * w := by
        have h1 : b2_l = Multiset.replicate (k + 1) w := Multiset.eq_replicate.mpr ⟨hb2c, hallw⟩
        rw [h1, Multiset.sum_replicate, smul_eq_mul]
      have hmx_le : maxSum Lb k ≤ k * w := by
        have h1 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := w)
          (fun x hx => (hLb_sp1 x (List.mem_of_mem_drop hx)).2)
        simp only [maxSum, List.length_drop] at h1 ⊢
        have h2 : Lb.length - (Lb.length - k) = k := by clear * - hk_le; omega
        rw [h2] at h1; exact h1
      have hmul : (k + 1) * w = k * w + w := by ring
      clear * - hs_eq hb2s hmb hmx_le hmul hw4; omega
    have hv1_in_c2 : v - 1 ∈ c2_l := by
      by_contra hno
      have hallv : ∀ u ∈ c2_l, u = v := fun u hu => by
        have h1 := hLc_sp1 u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))
        have h2 : u ≠ v - 1 := fun h => hno (h ▸ hu); clear * - h1 h2 hv4; omega
      have hs_eq : c2_l.sum = kc * v := by
        have h1 : c2_l = Multiset.replicate kc v := Multiset.eq_replicate.mpr ⟨hc2c, hallv⟩
        rw [h1, Multiset.sum_replicate, smul_eq_mul]
      have hmx_le : maxSum Lc (f2 - 3 - (k + 1)) ≤ (kc - 1) * v := by
        have h1 := list_sum_le_length_mul (L := Lc.drop (Lc.length - (f2 - 3 - (k + 1)))) (a := v)
          (fun z hz => (hLc_sp1 z (List.mem_of_mem_drop hz)).2)
        simp only [maxSum, List.length_drop] at h1 ⊢
        have h2 : f2 - 3 - (k + 1) = kc - 1 := by clear * - hk_le_f2; omega
        have h3 : Lc.length - (Lc.length - (f2 - 3 - (k + 1))) = kc - 1 := by clear * - h2 hkc_le hkc1; omega
        rw [h3] at h1; exact h1
      have hmul : kc * v = (kc - 1) * v + v := by
        calc kc * v = ((kc - 1) + 1) * v := by congr 1; clear * - hkc1; omega
          _ = (kc - 1) * v + v := by ring
      clear * - hs_eq hc2s hmc hmx_le hmul hv4; omega
    have hmin_s : min w v - 1 - 3 < s := by
      set m := min w v
      have hm4 : 4 ≤ m := le_min hw4 hv4
      have hLb_s : Lb.length * (m - 1) ≤ Lb.sum := list_length_mul_le_sum (fun x hx => by have h1 := (hLb_sp1 x hx).1; clear * - h1 m; omega)
      have hLc_s : Lc.length * (m - 1) ≤ Lc.sum := list_length_mul_le_sum (fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 m; omega)
      have hbf_cf_sum : 5 ≤ bf.sum + cf.sum := by
        rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp <;> clear * - hM2 hMy <;> omega
      have hmul_ge : 2 * (m - 1) + 3 * (Lb.length + Lc.length - 2) ≤ Lb.length * (m - 1) + Lc.length * (m - 1) := by
        have hlen2 : 2 ≤ Lb.length + Lc.length := by clear * - hcd' hf1 hf2; omega
        have h1 : Lb.length * (m - 1) + Lc.length * (m - 1) = (Lb.length + Lc.length) * (m - 1) := by ring
        rw [h1]
        have h2 : (Lb.length + Lc.length) = 2 + (Lb.length + Lc.length - 2) := by clear * - hlen2; omega
        have h3 : (Lb.length + Lc.length) * (m - 1) = 2 * (m - 1) + (Lb.length + Lc.length - 2) * (m - 1) := by
          conv_lhs => rw [h2]; rw [Nat.add_mul]
        have h4 : 3 * (Lb.length + Lc.length - 2) ≤ (Lb.length + Lc.length - 2) * (m - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by clear * - hm4; omega)
        clear * - h3 h4; omega
      have h2m : 2 * m ≤ w + v := by clear * - m; omega
      clear * - hLb_s hLc_s hbf_cf_sum hmul_ge hb_sum hc_sum hpqs' hcd' hf1 hf2 hm4 h2m; omega
    rcases hside with ⟨hwv, hkc2⟩ | ⟨hvw, hk2⟩
    · by_cases hw_lt_v : w < v
      · have hc2_er_ne : c2_l.erase (v - 1) ≠ 0 := by
          intro h0; have h1 := congrArg Multiset.card (Multiset.cons_erase hv1_in_c2)
          rw [h0, Multiset.card_cons, Multiset.card_zero] at h1; clear * - h1 hc2c hkc2; omega
        rcases Multiset.exists_mem_of_ne_zero hc2_er_ne with ⟨y0, hy0⟩
        have hy0_b := hLc_sp1 y0 (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr
          (Or.inr ((Multiset.cons_erase hv1_in_c2) ▸ Multiset.mem_cons_of_mem hy0))))
        have hgl := h2_c2_sp1_optB hf1 hf2 hs1 hpqs' hw4 hv4 rfl rfl (by clear * - hy0_b hw_lt_v hw4 hv4; omega) hy0_b.2
          (by clear * - hmin_s hwv; omega)
          hM2 hndvd hM_in hy_in hbf_M hcf_M hb1_M hb2_M hc1_M hc2_M hbf_cf_card
          (by clear * - hb2c hc2c hk_le_f2 hf2; omega) hcard1 hw1_in_b2 hv1_in_c2 hy0
          (by clear * - heq hb2s hc2s; omega) hb_s_tot hc_s_tot
        refine h2_real_cast rfl rfl ?_ ?_ hgl
        · rw [hspb]
        · rw [hspc]
      · have hw_eq_v : w = v := by clear * - hwv hw_lt_v; omega
        by_cases h_w_in_c2er : w ∈ c2_l.erase (v - 1)
        · have hgl := h2_c2_sp1_optB hf1 hf2 hs1 hpqs' hw4 hv4 rfl rfl (by clear * - hw4; omega)
            (by clear * - hw_eq_v; omega) (by clear * - hmin_s hwv; omega)
            hM2 hndvd hM_in hy_in hbf_M hcf_M hb1_M hb2_M hc1_M hc2_M hbf_cf_card
            (by clear * - hb2c hc2c hk_le_f2 hf2; omega) hcard1 hw1_in_b2 hv1_in_c2 h_w_in_c2er
            (by clear * - heq hb2s hc2s; omega) hb_s_tot hc_s_tot
          refine h2_real_cast rfl rfl ?_ ?_ hgl
          · rw [hspb]
          · rw [hspc]
        · -- c2_l.erase (v - 1) has v - 1 = w - 1! So c.erase (w - 1) still has w - 1 and w!
          have hc2_er_ne : c2_l.erase (v - 1) ≠ 0 := by
            intro h0; have h1 := congrArg Multiset.card (Multiset.cons_erase hv1_in_c2)
            rw [h0, Multiset.card_cons, Multiset.card_zero] at h1; clear * - h1 hc2c hkc2; omega
          rcases Multiset.exists_mem_of_ne_zero hc2_er_ne with ⟨u0, hu0⟩
          have hu0_b := hLc_sp1 u0 (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr
            (Or.inr ((Multiset.cons_erase hv1_in_c2) ▸ Multiset.mem_cons_of_mem hu0))))
          have hu0_eq : u0 = w - 1 := by
            have hne : u0 ≠ w := fun h => h_w_in_c2er (h ▸ hu0); clear * - hu0_b hne hw_eq_v hw4; omega
          have hw1_in_b : w - 1 ∈ w ::ₘ (bf + (Lb : Multiset ℕ)) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (hLb_hd ▸ List.getElem_mem _))))
          have hw1_in_c : w - 1 ∈ v ::ₘ (cf + (Lc : Multiset ℕ)) :=
            Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (by rw [hw_eq_v]; exact hLc_hd ▸ List.getElem_mem _))))
          have hM_lt_w1 : M < w - 1 := by
            by_contra hge
            have hball : ∀ u ∈ w ::ₘ (bf + (Lb : Multiset ℕ)), w - 1 ≤ u ∧ u ≤ w := fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hw4; omega)
              rcases Multiset.mem_add.mp hu' with h1 | h2
              · exact ⟨by have h3 := hbf_M u h1; clear * - h3 hge; omega, le_trans (hbf_wp u h1) hwp_w⟩
              · exact hLb_sp1 u (Multiset.mem_coe.mp h2)
            have hcall : ∀ u ∈ v ::ₘ (cf + (Lc : Multiset ℕ)), w - 1 ≤ u ∧ u ≤ w := fun u hu => by
              rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hw_eq_v hw4; omega)
              rcases Multiset.mem_add.mp hu' with h1 | h2
              · exact ⟨by have h3 := hcf_M u h1; clear * - h3 hge; omega, by have h3 := hcf_vp u h1; clear * - h3 hvp_v hw_eq_v; omega⟩
              · have h3 := hLc_sp1 u (Multiset.mem_coe.mp h2); clear * - h3 hw_eq_v; omega
            rcases hsp2 with ⟨a, ha, b', hb', hab⟩ | ⟨a, ha, b', hb', hab⟩
            · have h1 := hball a ha; have h2 := hball b' hb'; clear * - h1 h2 hab hw4; omega
            · have h1 := hcall a ha; have h2 := hcall b' hb'; clear * - h1 h2 hab hw4; omega
          have hber_nc : ∃ a ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1),
              ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1), a < t := by
            have hne_er : (bf + (Lb : Multiset ℕ)).erase (w - 1) ≠ 0 := by
              intro h0
              have hw1_in_tot : w - 1 ∈ bf + (Lb : Multiset ℕ) :=
                Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (hLb_hd ▸ List.getElem_mem _)))
              have h1 := congrArg Multiset.card (Multiset.cons_erase hw1_in_tot)
              rw [h0, Multiset.card_cons, Multiset.card_zero] at h1
              simp only [Multiset.card_cons] at hb_c3; clear * - h1 hb_c3; omega
            rcases Multiset.exists_mem_of_ne_zero hne_er with ⟨u, hu⟩
            have hw1_in_tot : w - 1 ∈ bf + (Lb : Multiset ℕ) :=
              Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr (hLb_hd ▸ List.getElem_mem _)))
            have hu_in : u ∈ bf + (Lb : Multiset ℕ) := (Multiset.cons_erase hw1_in_tot) ▸ Multiset.mem_cons_of_mem hu
            have hu_lt : u < w := by
              have hwp_lt_w : wp < w := by clear * - hwp_lt_vp hvp_v hw_eq_v; omega
              rcases Multiset.mem_add.mp hu_in with h1 | h2
              · exact lt_of_le_of_lt (hbf_wp u h1) hwp_lt_w
              · exact lt_of_le_of_lt (hb_b u (Multiset.mem_coe.mp h2)).2 hwp_lt_w
            have hu_er : u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1) := by
              have h1 : w ::ₘ (bf + (Lb : Multiset ℕ)) = (w - 1) ::ₘ w ::ₘ (bf + (Lb : Multiset ℕ)).erase (w - 1) := by
                conv_lhs => rw [(Multiset.cons_erase hw1_in_tot).symm, Multiset.cons_swap]
              rw [h1, Multiset.erase_cons_head]; exact Multiset.mem_cons_of_mem hu
            have hw_er : w ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1) :=
              (Multiset.mem_erase_of_ne (by clear * - hw4; omega)).mpr (Multiset.mem_cons_self _ _)
            exact ⟨u, hu_er, w, hw_er, hu_lt⟩
          have hcer_nc : ∃ a ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1),
              ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1), a < t := by
            have hu0_er : u0 ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1) := by
              have h1 : v ::ₘ (cf + (Lc : Multiset ℕ)) = (w - 1) ::ₘ v ::ₘ (cf + (c1 + c2_l.erase (v - 1))) := by
                conv_lhs => rw [hspc, (Multiset.cons_erase hv1_in_c2).symm]
                rw [hw_eq_v]; simp only [← Multiset.singleton_add]; ac_rfl
              rw [h1, Multiset.erase_cons_head]
              exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hu0))))
            have hv_er : v ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1) :=
              (Multiset.mem_erase_of_ne (by clear * - hw_eq_v hw4; omega)).mpr (Multiset.mem_cons_self _ _)
            exact ⟨u0, hu0_er, v, hv_er, by clear * - hu0_eq hw_eq_v hw4; omega⟩
          have hsp2_er : (∃ a ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))).erase (w - 1), a + 2 ≤ t) ∨
              (∃ a ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))).erase (w - 1), a + 2 ≤ t) := by
            rcases Multiset.mem_add.mp hM_in with hMb | hMc
            · left
              exact ⟨M, (Multiset.mem_erase_of_ne (by clear * - hM_lt_w1; omega)).mpr (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hMb))),
                w, (Multiset.mem_erase_of_ne (by clear * - hw4; omega)).mpr (Multiset.mem_cons_self _ _), by clear * - hM_lt_w1 hw4; omega⟩
            · right
              exact ⟨M, (Multiset.mem_erase_of_ne (by clear * - hM_lt_w1; omega)).mpr (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hMc))),
                v, (Multiset.mem_erase_of_ne (by clear * - hw_eq_v hw4; omega)).mpr (Multiset.mem_cons_self _ _), by clear * - hM_lt_w1 hw_eq_v hw4; omega⟩
          have hs_gt : w - 1 - 3 < s := by
            have hLb_s : Lb.length * (w - 1) ≤ Lb.sum := list_length_mul_le_sum (fun x hx => (hLb_sp1 x hx).1)
            have hLc_s : Lc.length * (w - 1) ≤ Lc.sum := list_length_mul_le_sum (fun z hz => by have h1 := (hLc_sp1 z hz).1; clear * - h1 hw_eq_v; omega)
            have hbf_cf_sum : 5 ≤ bf.sum + cf.sum := by
              rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp <;> clear * - hM2 hMy <;> omega
            have hmul_ge : 2 * (w - 1) + 3 * (Lb.length + Lc.length - 2) ≤ Lb.length * (w - 1) + Lc.length * (w - 1) := by
              have hlen2 : 2 ≤ Lb.length + Lc.length := by clear * - hcd' hf1 hf2; omega
              have h1 : Lb.length * (w - 1) + Lc.length * (w - 1) = (Lb.length + Lc.length) * (w - 1) := by ring
              rw [h1]
              have h2 : (Lb.length + Lc.length) = 2 + (Lb.length + Lc.length - 2) := by clear * - hlen2; omega
              have h3 : (Lb.length + Lc.length) * (w - 1) = 2 * (w - 1) + (Lb.length + Lc.length - 2) * (w - 1) := by
                conv_lhs => rw [h2]; rw [Nat.add_mul]
              have h4 : 3 * (Lb.length + Lc.length - 2) ≤ (Lb.length + Lc.length - 2) * (w - 1) := by
                rw [mul_comm]; exact Nat.mul_le_mul_left _ (by clear * - hw4; omega)
              clear * - h3 h4; omega
            clear * - hLb_s hLc_s hbf_cf_sum hmul_ge hb_sum hc_sum hpqs' hcd' hf1 hf2 hw4 hw_eq_v; omega
          have hsol := h2_c1_solve_opWB_eq (d := d) (p := max f1 f2) (q := min f1 f2) (s := s) (x0 := w - 1)
            (b := w ::ₘ (bf + (Lb : Multiset ℕ))) (c := v ::ₘ (cf + (Lc : Multiset ℕ)))
            (by clear * - hf1 hf2; omega) (by clear * - hf1 hf2; omega) hs1 (by clear * - hpqs'; omega)
            (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hw4; omega); rcases Multiset.mem_add.mp hu' with h1 | h2; exact le_trans hM2 (hbf_M u h1); exact hLb_ge2 u (Multiset.mem_coe.mp h2))
            (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hv4; omega); rcases Multiset.mem_add.mp hu' with h1 | h2; exact le_trans hM2 (hcf_M u h1); exact hLc_ge2 u (Multiset.mem_coe.mp h2))
            (by simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; clear * - hb_sum; omega)
            (by simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe]; clear * - hc_sum; omega)
            (by simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card]; clear * - hbf_cf_card hcd' hf1 hf2; omega)
            (by clear * - hw4; omega) hs_gt hw1_in_b hw1_in_c hber_nc hcer_nc hsp2_er
          by_cases hle : f1 ≤ f2
          · rw [max_eq_right hle, min_eq_left hle] at hsol
            exact h2_real_cast rfl (Multiset.cons_swap f2 f1 _) rfl rfl hsol
          · rw [max_eq_left (by clear * - hle; omega), min_eq_right (by clear * - hle; omega)] at hsol; exact hsol
    · -- Symmetric: v < w ∧ 2 ≤ k + 1! Swap b and c into h2_c2_sp1_optB!
      have hb2_er_ne : b2_l.erase (w - 1) ≠ 0 := by
        intro h0; have h1 := congrArg Multiset.card (Multiset.cons_erase hw1_in_b2)
        rw [h0, Multiset.card_cons, Multiset.card_zero] at h1; clear * - h1 hb2c hk2; omega
      rcases Multiset.exists_mem_of_ne_zero hb2_er_ne with ⟨y0, hy0⟩
      have hy0_b := hLb_sp1 y0 (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr
        (Or.inr ((Multiset.cons_erase hw1_in_b2) ▸ Multiset.mem_cons_of_mem hy0))))
      have hgl := h2_swap_bc (h2_c2_sp1_optB (bf := cf) (cf := bf) (b1 := c1) (b2_l := c2_l) (c1 := b1) (c2_l := b2_l)
        hf1 hf2 hs1 hpqs' hv4 hw4 rfl rfl (by clear * - hy0_b hvw hw4 hv4; omega) hy0_b.2
        (by clear * - hmin_s hvw; omega)
        hM2 hndvd (by rwa [add_comm]) (by rwa [add_comm]) hcf_M hbf_M hc1_M hc2_M hb1_M hb2_M
        (by clear * - hbf_cf_card; omega)
        (by clear * - hb2c hc2c hk_le_f2 hf2; omega) (by clear * - hcard1; omega)
        hv1_in_c2 hw1_in_b2 hy0 (by clear * - heq hb2s hc2s; omega) hc_s_tot hb_s_tot)
      refine h2_real_cast rfl rfl ?_ ?_ hgl
      · rw [hspb]
      · rw [hspc]
  -- Run f2 = p using h2_c2_my_hlo for the upper bound on cf.sum + 1.
  have hcases_ext :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ wp ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x) ∧
        (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)) := by
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3, Or.inl hLb_ne⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hbf0_M h1,
        ⟨w - 1, hLb_hd ▸ List.getElem_mem _, by clear * - hw4; omega⟩, Or.inl hLc_ne⟩))
  have hDlo_p := h2_c2_my_d2_lo_le hq4 hqp hs1 hpqs hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hM2 hMy hndvd
    hb_sum hc_sum hcard hcases_ext hLb0_vp
  have hsb_hi_p : bf.sum + 1 ≤ p + s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDlo_p
  have hsc_hi_p : cf.sum + 1 ≤ p + s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDlo_p
  have hcf_le_p : p - 3 ≤ Lb.length → cf.sum + 1 ≤ bf.sum + maxSum Lb (p - 3) + w - 1 := by
    intro hpb
    have hhlo := (h2_c2_my_hlo hq4 hqp hs1 hpqs hsb hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hM2 hMy
      hb_sum hc_sum hcard hDlo_p hcases_ext hLb0_vp).1
    set Dp := max p (max (bf.sum + 1) (cf.sum + 1))
    have hgb_le : gcMinK Lb w (Dp - bf.sum) ≤ p - 3 := by clear * - hhlo; omega
    have hhi_b : Dp - bf.sum ≤ Lb.sum + (w - 1) := by
      have hDp_le : Dp ≤ p + s := hDlo_p
      clear * - hDp_le hb_sum hpqs hq4 hw4; omega
    have hsp := (gcMinK_spec (L := Lb) (w := w) (t := Dp - bf.sum) hhi_b).2
    have hmono := maxSum_mono Lb hgb_le
    have hcf_Dp : cf.sum + 1 ≤ Dp := le_trans (le_max_right _ _) (le_max_right _ _)
    clear * - hsp hmono hcf_Dp hw4; omega
  have hp4 : 4 ≤ p := by clear * - hq4 hqp; omega
  have hpqs_qp : q + p + s = d := by clear * - hpqs; omega
  have hcard_qp : Lb.length + Lc.length = q + p - 6 := by clear * - hcard; omega
  have hok_p := hsp1_bounds q p hq4 hp4 hpqs_qp hcard_qp hsb_hi_p hsc_hi_p hcf_le_p
  rcases h2_c2_sp1_at_f2 hq4 hp4 hs1 hpqs_qp hsb hsc hLb_ne hLc_ne hb_b hc_b hLb_sp1 hLc_sp1
      hLb_hd hLc_hd hwp3 hwp_w hvp_v hwp_lt_vp hwp_s hw4 hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_wp hcf_vp
      hbf_cf_card hwp_in_b hvp_in_c hb_c3 hc_c3 hb_nc hc_nc hsp2 hb_sum hc_sum hcard_qp hcases
      hok_p.1 hok_p.2.1 hok_p.2.2 with hsol | ⟨kp, hkp_lt, hkcp1, hkcp_le, hmb_p, hmc_p, heq_p⟩
  · exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl rfl hsol
  · by_cases hside_p : (w ≤ v ∧ 2 ≤ p - 3 - kp) ∨ (v < w ∧ 2 ≤ kp + 1)
    · exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl rfl
        (hsolve_gap_ge2 q p kp hq4 hp4 hpqs_qp hcard_qp hkp_lt hkcp1 hkcp_le hmb_p hmc_p heq_p hside_p)
    · have hkp_le_Lb : kp + 1 ≤ Lb.length := by have h1 := lt_of_lt_of_le hkp_lt (min_le_left _ _); clear * - h1; omega
      have hkp_le_p3 : kp + 1 ≤ p - 3 := by have h1 := lt_of_lt_of_le hkp_lt (min_le_right _ _); clear * - h1; omega
      have hLb_ge_3len : 3 * Lb.length ≤ Lb.sum := by
        have h1 := list_length_mul_le_sum (L := Lb) (a := 3) hLb_ge3; clear * - h1; omega
      have hLc_ge_3len : 3 * Lc.length ≤ Lc.sum := by
        have h1 := list_length_mul_le_sum (L := Lc) (a := 3) hLc_ge3; clear * - h1; omega
      have hLb_sum_ge_w1 : w - 1 ≤ Lb.sum := by
        have h1 : Lb.take 1 = [Lb[0]'(List.length_pos_of_ne_nil hLb_ne)] := by
          cases Lb with | nil => exact absurd rfl hLb_ne | cons a t => rfl
        have h2 := minSum_add_maxSum_compl Lb (k := 1) (List.length_pos_of_ne_nil hLb_ne)
        simp only [minSum, h1, List.sum_singleton, hLb_hd] at h2; clear * - h2; omega
      have hLc_sum_ge_v1 : v - 1 ≤ Lc.sum := by
        have h1 : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
          cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
        have h2 := minSum_add_maxSum_compl Lc (k := 1) (List.length_pos_of_ne_nil hLc_ne)
        simp only [minSum, h1, List.sum_singleton, hLc_hd] at h2; clear * - h2; omega
      have hbf_le_2w1 : bf.sum ≤ 2 * w - 1 := by
        have hM_w1 : M ≤ w - 1 := by have h1 := (hb_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLb_ne))).1; clear * - h1 hLb_hd; omega
        rcases hcases with ⟨rfl, rfl, hyw⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyw⟩ | ⟨rfl, rfl, _⟩
        · simp; clear * - hM_w1 hyw hwp_w hw4; omega
        · simp; clear * - hM_w1 hw4; omega
        · simp; clear * - hyw hwp_w hw4; omega
        · simp
      have hcf_le_2v1 : cf.sum ≤ 2 * v - 1 := by
        have hM_v1 : M ≤ v - 1 := by have h1 := (hc_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))).1; clear * - h1 hLc_hd; omega
        rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩
        · simp
        · simp; clear * - hyv hvp_v hv4; omega
        · simp; clear * - hM_v1 hv4; omega
        · simp; clear * - hM_v1 hyv hvp_v hv4; omega
      have hmn_b1 : minSum Lb 1 = w - 1 := by
        have htake1 : Lb.take 1 = [Lb[0]'(List.length_pos_of_ne_nil hLb_ne)] := by
          cases Lb with | nil => exact absurd rfl hLb_ne | cons a t => rfl
        simp [minSum, htake1, hLb_hd]
      have hmn_c1 : minSum Lc 1 = v - 1 := by
        have htake1 : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
          cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
        simp [minSum, htake1, hLc_hd]
      have hsb_sc_hi_q : bf.sum + 1 ≤ q + s ∧ cf.sum + 1 ≤ q + s := by
        by_cases hwv : w ≤ v
        · have hkcp_1 : p - 3 - kp = 1 := by clear * - hwv hside_p hkcp1; omega
          have hkp_eq : kp + 1 = p - 3 := by clear * - hkp_le_p3 hkcp_1; omega
          have h3b : 3 * (p - 3) ≤ minSum Lb (p - 3) := by
            have h1 := list_length_mul_le_sum (L := Lb.take (p - 3)) (a := 3) (fun x hx => hLb_ge3 x (List.mem_of_mem_take hx))
            simp only [minSum, List.length_take] at h1 ⊢
            rw [min_eq_left (by clear * - hkp_le_Lb hkp_eq; omega)] at h1; clear * - h1; omega
          have heq1 : bf.sum + minSum Lb (p - 3) = cf.sum + (v - 1) := by
            rw [hkcp_1, hmn_c1, hkp_eq] at heq_p; exact heq_p
          exact ⟨by clear * - hLb_ge_3len hkp_le_Lb hkp_eq hb_sum hpqs hw4 hp4; omega,
            by clear * - h3b heq1 hcf_le_2v1 hLc_sum_ge_v1 hc_sum hpqs hv4 hp4; omega⟩
        · have hkp_0 : kp = 0 := by clear * - hwv hside_p; omega
          have hkcp_eq : p - 3 - kp = p - 3 := by clear * - hkp_0; omega
          have h3c : 3 * (p - 3) ≤ minSum Lc (p - 3) := by
            have h1 := list_length_mul_le_sum (L := Lc.take (p - 3)) (a := 3) (fun z hz => hLc_ge3 z (List.mem_of_mem_take hz))
            simp only [minSum, List.length_take] at h1 ⊢
            rw [min_eq_left (by clear * - hkcp_le hkcp_eq; omega)] at h1; clear * - h1; omega
          have heq1 : bf.sum + (w - 1) = cf.sum + minSum Lc (p - 3) := by
            rw [hkp_0, zero_add, hmn_b1, Nat.sub_zero] at heq_p; exact heq_p
          exact ⟨by clear * - h3c heq1 hbf_le_2w1 hLb_sum_ge_w1 hb_sum hpqs hw4 hp4; omega,
            by clear * - hLc_ge_3len hkcp_le hkcp_eq hc_sum hpqs hv4 hp4; omega⟩
      have hsb_hi_q : bf.sum + 1 ≤ q + s := hsb_sc_hi_q.1
      have hsc_hi_q : cf.sum + 1 ≤ q + s := hsb_sc_hi_q.2
      have hcf_le_q : q - 3 ≤ Lb.length → cf.sum + 1 ≤ bf.sum + maxSum Lb (q - 3) + w - 1 := by
        intro hqb
        have hq3_pos : 1 ≤ q - 3 := by clear * - hq4; omega
        have hmx_step : maxSum Lb (q - 4) + (w - 1) ≤ maxSum Lb (q - 3) := by
          have h1 : Lb.drop (Lb.length - (q - 3)) =
              [Lb[Lb.length - (q - 3)]'(by clear * - hqb hq4; omega)] ++ Lb.drop (Lb.length - (q - 4)) := by
            rw [List.singleton_append, show Lb.length - (q - 4) = Lb.length - (q - 3) + 1 by clear * - hqb hq4; omega]
            exact List.drop_eq_getElem_cons (by clear * - hqb hq4; omega)
          have h2 := congrArg List.sum h1
          simp only [List.sum_append, List.sum_singleton] at h2
          have h3 := (hLb_sp1 _ (List.getElem_mem (by clear * - hqb hq4; omega : Lb.length - (q - 3) < Lb.length))).1
          dsimp only [maxSum]; clear * - h2 h3; omega
        by_cases hwv : w ≤ v
        · have hkcp_1 : p - 3 - kp = 1 := by clear * - hwv hside_p hkcp1; omega
          have hkp_eq : kp + 1 = p - 3 := by clear * - hkp_le_p3 hkcp_1; omega
          have heq1 : bf.sum + minSum Lb (p - 3) = cf.sum + (v - 1) := by
            rw [hkcp_1, hmn_c1, hkp_eq] at heq_p; exact heq_p
          have hLc_pos := List.length_pos_of_ne_nil hLc_ne
          have hb_cmpl := minSum_add_maxSum_compl Lb (k := p - 3) (by clear * - hkp_le_Lb hkp_eq; omega)
          have hc_cmpl := minSum_add_maxSum_compl Lc (k := 1) hLc_pos
          rw [hmn_c1] at hc_cmpl
          have hb1_le : Lb.length - (p - 3) ≤ q - 4 := by clear * - hcard hLc_pos hkp_le_Lb hkp_eq hq4 hqp; omega
          have hv_le : v ≤ maxSum Lb (q - 4) + w := by
            have hmono := maxSum_mono Lb hb1_le
            clear * - heq1 hb_cmpl hc_cmpl hb_sum hc_sum hmono hv4; omega
          rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩ | ⟨rfl, rfl, _⟩ | ⟨hbf0, rfl, hyv⟩
          · simp; clear * - hw4; omega
          · simp only [Multiset.sum_singleton]; clear * - hv_le hmx_step hyv hvp_v hM2 hw4; omega
          · simp only [Multiset.sum_singleton]; clear * - hmx_step hMy hw4; omega
          · subst hbf0
            have hM_or := hbf0_M rfl (Lb[0]'(List.length_pos_of_ne_nil hLb_ne)) (List.getElem_mem _)
            rw [hLb_hd] at hM_or
            simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            rcases hM_or with h2M | hy_w
            · clear * - hv_le hmx_step hyv hvp_v h2M hM2 hw4; omega
            · clear * - hv_le hmx_step hy_w hMy hwv hw4; omega
        · have h1_mx : w - 1 ≤ maxSum Lb (q - 3) := by clear * - hmx_step; omega
          rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩
          · simp; clear * - hw4; omega
          · simp only [Multiset.sum_singleton]; clear * - hyv hvp_v h1_mx hM2 hwv hw4; omega
          · simp only [Multiset.sum_singleton]; clear * - h1_mx hMy hw4; omega
          · simp only [Multiset.sum_zero, zero_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            clear * - hyv hvp_v h1_mx hMy hwv hw4; omega
      have hok_q := hsp1_bounds p q hp4 hq4 hpqs hcard hsb_hi_q hsc_hi_q hcf_le_q
      rcases h2_c2_sp1_at_f2 hp4 hq4 hs1 hpqs hsb hsc hLb_ne hLc_ne hb_b hc_b hLb_sp1 hLc_sp1
          hLb_hd hLc_hd hwp3 hwp_w hvp_v hwp_lt_vp hwp_s hw4 hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_wp hcf_vp
          hbf_cf_card hwp_in_b hvp_in_c hb_c3 hc_c3 hb_nc hc_nc hsp2 hb_sum hc_sum hcard hcases
          hok_q.1 hok_q.2.1 hok_q.2.2 with hsol | ⟨kq, hkq_lt, hkcq1, hkcq_le, hmb_q, hmc_q, heq_q⟩
      · exact hsol
      · by_cases hside_q : (w ≤ v ∧ 2 ≤ q - 3 - kq) ∨ (v < w ∧ 2 ≤ kq + 1)
        · exact hsolve_gap_ge2 p q kq hp4 hq4 hpqs hcard hkq_lt hkcq1 hkcq_le hmb_q hmc_q heq_q hside_q
        · exfalso
          have hkq_le_Lb : kq + 1 ≤ Lb.length := by have h1 := lt_of_lt_of_le hkq_lt (min_le_left _ _); clear * - h1; omega
          have hkq_le_q3 : kq + 1 ≤ q - 3 := by have h1 := lt_of_lt_of_le hkq_lt (min_le_right _ _); clear * - h1; omega
          have hLb_pos := List.length_pos_of_ne_nil hLb_ne
          have hLc_pos := List.length_pos_of_ne_nil hLc_ne
          -- Both f2 = p and f2 = q hit single-element crossing gap!
          by_cases hwv : w ≤ v
          · have hkcp_1 : p - 3 - kp = 1 := by clear * - hwv hside_p hkcp1; omega
            have hkcq_1 : q - 3 - kq = 1 := by clear * - hwv hside_q hkcq1; omega
            rw [hkcp_1, hmn_c1] at heq_p
            rw [hkcq_1, hmn_c1] at heq_q
            have hkp_eq : kp + 1 = p - 3 := by clear * - hkp_le_p3 hkcp_1; omega
            have hkq_eq : kq + 1 = q - 3 := by clear * - hkq_le_q3 hkcq_1; omega
            have hqp_eq : p = q := by
              by_contra hne
              have hlt : q - 3 < p - 3 := by clear * - hqp hne hq4; omega
              have hstrict : minSum Lb (q - 3) < minSum Lb (p - 3) := by
                have h1 := minSum_succ_ge_add_one (fun x hx => le_trans (by decide : 1 ≤ 2) (hLb_ge2 x hx)) (k := q - 3)
                  (by clear * - hkp_le_Lb hkp_eq hlt; omega)
                have h2 := minSum_mono Lb (by clear * - hlt; omega : q - 3 + 1 ≤ p - 3)
                clear * - h1 h2; omega
              rw [hkp_eq] at heq_p; rw [hkq_eq] at heq_q; clear * - heq_p heq_q hstrict; omega
            have hb_compl := minSum_add_maxSum_compl Lb (k := p - 3) (by clear * - hkp_le_Lb hkp_eq; omega)
            have hc_compl := minSum_add_maxSum_compl Lc (k := 1) hLc_pos
            rw [hmn_c1] at hc_compl
            have hrem_eq : (Lb.length - (p - 3)) + (Lc.length - 1) = p - 4 := by
              clear * - hcard hqp_eq hkp_le_Lb hkp_eq hLc_pos hq4; omega
            have hrem_sum : maxSum Lb (Lb.length - (p - 3)) + w = maxSum Lc (Lc.length - 1) + v := by
              rw [hkp_eq] at heq_p; clear * - heq_p hb_compl hc_compl hb_sum hc_sum; omega
            by_cases hc1_0 : Lc.length - 1 = 0
            · have hmx_c0 : maxSum Lc (Lc.length - 1) = 0 := by rw [hc1_0]; simp [maxSum]
              have hb1_eq : Lb.length - (p - 3) = p - 4 := by clear * - hrem_eq hc1_0; omega
              have hmb_eq : minSum Lb (p - 3) = maxSum Lb (p - 4) + (w - 1) := by
                rw [show p - 4 = kp by clear * - hkp_eq hp4; omega, ← hkp_eq]; exact hmb_p
              rw [hmx_c0, zero_add, hb1_eq] at hrem_sum
              rw [hkp_eq] at heq_p
              have hsb_eq_sc : bf.sum = cf.sum := by
                clear * - heq_p hrem_sum hmb_eq hw4 hv4; omega
              rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp at hsb_eq_sc <;> clear * - hsb_eq_sc hM2 hMy <;> omega
            · have hc1_pos : 1 ≤ Lc.length - 1 := by clear * - hc1_0; omega
              have hmx_c_ge : (Lc.length - 1) * (v - 1) ≤ maxSum Lc (Lc.length - 1) := by
                have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (Lc.length - 1))) (a := v - 1)
                  (fun z hz => (hLc_sp1 z (List.mem_of_mem_drop hz)).1)
                simp only [maxSum, List.length_drop] at h1 ⊢
                rw [show Lc.length - (Lc.length - (Lc.length - 1)) = Lc.length - 1 by clear * - hLc_pos; omega] at h1; exact h1
              have hdrop_split : maxSum Lb (Lb.length - (p - 3)) + (Lc.length - 1) * (w - 1) ≤ maxSum Lb (p - 4) := by
                set r1 := Lb.length - (p - 3)
                set c1k := Lc.length - 1
                have hr_sum : r1 + c1k = p - 4 := hrem_eq
                have h1 : Lb.drop (Lb.length - (p - 4)) =
                    (Lb.drop (Lb.length - (p - 4))).take c1k ++ Lb.drop (Lb.length - r1) := by
                  conv_lhs => rw [← List.take_append_drop c1k (Lb.drop (Lb.length - (p - 4)))]
                  rw [List.drop_drop, show Lb.length - (p - 4) + c1k = Lb.length - r1 by clear * - hr_sum hkp_le_Lb hkp_eq hp4; omega]
                have h2 := congrArg List.sum h1
                rw [List.sum_append] at h2
                have h3 := list_length_mul_le_sum (L := (Lb.drop (Lb.length - (p - 4))).take c1k) (a := w - 1)
                  (fun x hx => (hLb_sp1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))).1)
                have hlen : ((Lb.drop (Lb.length - (p - 4))).take c1k).length = c1k := by
                  simp [List.length_take, List.length_drop]; clear * - hr_sum hkp_le_Lb hkp_eq hp4; omega
                rw [hlen] at h3
                dsimp only [maxSum]; clear * - h2 h3; omega
              rw [hkp_eq] at heq_p
              rw [hkp_eq, show kp = p - 4 by clear * - hkp_eq hp4; omega] at hmb_p
              have hcf_ge : (Lc.length - 1) * (w - 1) + (Lc.length - 1) * (v - 1) ≤ cf.sum - bf.sum := by
                clear * - hdrop_split hrem_sum hmx_c_ge hmb_p heq_p hw4 hv4; omega
              have h1_le : (w - 1) + (v - 1) ≤ cf.sum - bf.sum := by
                have h1 : 1 * (w - 1) ≤ (Lc.length - 1) * (w - 1) := Nat.mul_le_mul_right _ hc1_pos
                have h2 : 1 * (v - 1) ≤ (Lc.length - 1) * (v - 1) := Nat.mul_le_mul_right _ hc1_pos
                clear * - hcf_ge h1 h2; omega
              rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hyv⟩ | ⟨rfl, rfl, _⟩ | ⟨hbf0, rfl, hyv⟩
              · simp at h1_le; clear * - h1_le hw4 hv4; omega
              · simp only [Multiset.sum_singleton] at h1_le; clear * - h1_le hyv hvp_v hM2 hw4 hv4; omega
              · simp only [Multiset.sum_singleton] at h1_le; clear * - h1_le hMy hw4 hv4; omega
              · subst hbf0
                have hM_or := hbf0_M rfl (Lb[0]'(List.length_pos_of_ne_nil hLb_ne)) (List.getElem_mem _)
                rw [hLb_hd] at hM_or
                simp only [Multiset.sum_zero, Nat.sub_zero, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at h1_le
                rcases hM_or with h2M | hy_w
                · clear * - h1_le hyv hvp_v h2M hM2 hw4 hv4; omega
                · clear * - h1_le hy_w hMy hwv hw4 hv4; omega
          · -- Symmetric: v < w ∧ kp = 0 ∧ kq = 0!
            have hkp_0 : kp = 0 := by clear * - hwv hside_p; omega
            have hkq_0 : kq = 0 := by clear * - hwv hside_q; omega
            rw [hkp_0, zero_add, hmn_b1, Nat.sub_zero] at heq_p
            rw [hkq_0, zero_add, hmn_b1, Nat.sub_zero] at heq_q
            have hqp_eq : p = q := by
              by_contra hne
              have hlt : q - 3 < p - 3 := by clear * - hqp hne hq4; omega
              have hstrict : minSum Lc (q - 3) < minSum Lc (p - 3) := by
                have h1 := minSum_succ_ge_add_one (fun z hz => le_trans (by decide : 1 ≤ 2) (hLc_ge2 z hz)) (k := q - 3)
                  (by clear * - hkcp_le hkp_0 hlt; omega)
                have h2 := minSum_mono Lc (by clear * - hlt; omega : q - 3 + 1 ≤ p - 3)
                clear * - h1 h2; omega
              clear * - heq_p heq_q hstrict; omega
            have hb_compl := minSum_add_maxSum_compl Lb (k := 1) hLb_pos
            have hc_compl := minSum_add_maxSum_compl Lc (k := p - 3) (by clear * - hkcp_le hkp_0; omega)
            rw [hmn_b1] at hb_compl
            have hrem_eq : (Lb.length - 1) + (Lc.length - (p - 3)) = p - 4 := by
              clear * - hcard hqp_eq hkcp_le hkp_0 hLb_pos hq4; omega
            have hrem_sum : maxSum Lb (Lb.length - 1) + w = maxSum Lc (Lc.length - (p - 3)) + v := by
              clear * - heq_p hb_compl hc_compl hb_sum hc_sum; omega
            by_cases hb1_0 : Lb.length - 1 = 0
            · have hmx_b0 : maxSum Lb (Lb.length - 1) = 0 := by rw [hb1_0]; simp [maxSum]
              have hc1_eq : Lc.length - (p - 3) = p - 4 := by clear * - hrem_eq hb1_0; omega
              rw [hmx_b0, zero_add, hc1_eq] at hrem_sum
              have hmc_eq : minSum Lc (p - 3) = maxSum Lc (p - 4) + (v - 1) := by
                rw [hkp_0, Nat.sub_zero, show p - 3 - 1 = p - 4 by clear * - hp4; omega] at hmc_p; exact hmc_p
              have hsb_eq_sc : bf.sum = cf.sum := by
                clear * - heq_p hrem_sum hmc_eq hw4 hv4; omega
              rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp at hsb_eq_sc <;> clear * - hsb_eq_sc hM2 hMy <;> omega
            · have hb1_pos : 1 ≤ Lb.length - 1 := by clear * - hb1_0; omega
              have hmx_b_ge : (Lb.length - 1) * (w - 1) ≤ maxSum Lb (Lb.length - 1) := by
                have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - (Lb.length - 1))) (a := w - 1)
                  (fun x hx => (hLb_sp1 x (List.mem_of_mem_drop hx)).1)
                simp only [maxSum, List.length_drop] at h1 ⊢
                rw [show Lb.length - (Lb.length - (Lb.length - 1)) = Lb.length - 1 by clear * - hLb_pos; omega] at h1; exact h1
              have hdrop_split : maxSum Lc (Lc.length - (p - 3)) + (Lb.length - 1) * (v - 1) ≤ maxSum Lc (p - 4) := by
                set r1 := Lc.length - (p - 3)
                set b1k := Lb.length - 1
                have hr_sum : b1k + r1 = p - 4 := hrem_eq
                have h1 : Lc.drop (Lc.length - (p - 4)) =
                    (Lc.drop (Lc.length - (p - 4))).take b1k ++ Lc.drop (Lc.length - r1) := by
                  conv_lhs => rw [← List.take_append_drop b1k (Lc.drop (Lc.length - (p - 4)))]
                  rw [List.drop_drop, show Lc.length - (p - 4) + b1k = Lc.length - r1 by clear * - hr_sum hkcp_le hkp_0 hp4; omega]
                have h2 := congrArg List.sum h1
                rw [List.sum_append] at h2
                have h3 := list_length_mul_le_sum (L := (Lc.drop (Lc.length - (p - 4))).take b1k) (a := v - 1)
                  (fun z hz => (hLc_sp1 z (List.mem_of_mem_drop (List.mem_of_mem_take hz))).1)
                have hlen : ((Lc.drop (Lc.length - (p - 4))).take b1k).length = b1k := by
                  simp [List.length_take, List.length_drop]; clear * - hr_sum hkcp_le hkp_0 hp4; omega
                rw [hlen] at h3
                dsimp only [maxSum]; clear * - h2 h3; omega
              rw [hkp_0, Nat.sub_zero, show p - 3 - 1 = p - 4 by clear * - hp4; omega] at hmc_p
              have hbf_ge : (Lb.length - 1) * (w - 1) + (Lb.length - 1) * (v - 1) ≤ bf.sum - cf.sum := by
                clear * - hdrop_split hrem_sum hmx_b_ge hmc_p heq_p hw4 hv4; omega
              have h1_le : (w - 1) + (v - 1) ≤ bf.sum - cf.sum := by
                have h1 : 1 * (w - 1) ≤ (Lb.length - 1) * (w - 1) := Nat.mul_le_mul_right _ hb1_pos
                have h2 : 1 * (v - 1) ≤ (Lb.length - 1) * (v - 1) := Nat.mul_le_mul_right _ hb1_pos
                clear * - hbf_ge h1 h2; omega
              have hbf_lt : bf.sum ≤ M + y := by
                rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
              -- Here v < w, so M ≤ Lc[0] = v - 1, and y ≤ wp < vp ≤ v! Thus M + y ≤ 2*v - 2 < (w - 1) + (v - 1)!
              have hM_le : M ≤ v - 1 := by
                have h1 := (hc_b (Lc[0]'(List.length_pos_of_ne_nil hLc_ne)) (List.getElem_mem _)).1; clear * - h1 hLc_hd; omega
              have hy_le : y ≤ v - 1 := by
                rcases hcases with ⟨_, _, h⟩ | ⟨hbf, _, _⟩ | ⟨_, _, h⟩ | ⟨hbf, _, _⟩
                · clear * - h hwp_lt_vp hvp_v; omega
                · have hbf_s : bf.sum = M := by simp [hbf]
                  clear * - h1_le hbf_s hM_le hw4 hv4 hwv; omega
                · clear * - h hwp_lt_vp hvp_v; omega
                · have hbf_s : bf.sum = 0 := by simp [hbf]
                  clear * - h1_le hbf_s hw4 hv4; omega
              clear * - h1_le hbf_lt hM_le hy_le hwv hw4 hv4; omega

/-- Universal `kc = 0` GCD bound for `opWB`: holds for ANY `b2` with `b2.card = 1` or non-constant `b2`! -/
private lemma h2_gcd_nonconst_or_card1 {b2 : Multiset ℕ} {ex : ℕ}
    (hcard1 : 1 ≤ b2.card) (hex2 : 2 ≤ ex) (hb2 : ∀ x ∈ b2, 2 ≤ x) (hne : b2.sum ≠ ex)
    (hnc : b2.card = 1 ∨ ∃ u ∈ b2, ∃ t ∈ b2, u < t) :
    (b2 + {ex}).gcd * (b2.card + 1) ≤ max b2.sum ex := by
  set g := (b2 + {ex}).gcd
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos
    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self ex)))) (by omega)
  rcases hnc with hc1 | ⟨u, hu, t, ht, hut⟩
  · rcases Multiset.card_eq_one.mp hc1 with ⟨a0, rfl⟩
    simp only [Multiset.card_singleton, Multiset.sum_singleton] at hne ⊢
    have hga : g ∣ a0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self a0)))
    have hge : g ∣ ex := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self ex)))
    rcases hga with ⟨qa, hqa⟩
    rcases hge with ⟨qe, hqe⟩
    have hqa1 : 1 ≤ qa := by
      have ha0 := hb2 a0 (Multiset.mem_singleton_self a0); nlinarith only [hqa, ha0]
    have hqe1 : 1 ≤ qe := by nlinarith only [hqe, hex2]
    have hqne : qa ≠ qe := by intro h; subst h; omega
    rcases le_total qa qe with h | h
    · exact le_trans (Nat.mul_le_mul_left g (by omega : 1 + 1 ≤ qe)) (by rw [← hqe]; exact le_max_right a0 ex)
    · exact le_trans (Nat.mul_le_mul_left g (by omega : 1 + 1 ≤ qa)) (by rw [← hqa]; exact le_max_left a0 ex)
  · have hb2_eq : b2 = t ::ₘ b2.erase t := (Multiset.cons_erase ht).symm
    have her_c : (b2.erase t).card + 1 = b2.card := by
      have := congrArg Multiset.card hb2_eq; simp only [Multiset.card_cons] at this; omega
    have her_s : (b2.erase t).sum + t = b2.sum := by
      have := congrArg Multiset.sum hb2_eq; simp only [Multiset.sum_cons] at this; omega
    have hge_g : g * (b2.erase t).card ≤ (b2.erase t).sum := h2_ms_ge_sum (fun x hx => by
      have hxm : x ∈ b2 := hb2_eq ▸ Multiset.mem_cons_of_mem hx
      exact Nat.le_of_dvd (by have := hb2 x hxm; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hxm))))
    have h2g_t : 2 * g ≤ t := by
      have hgu : g ≤ u := Nat.le_of_dvd (by have := hb2 u hu; omega)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
      have hgt : g ∣ t := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl ht))
      rcases hgt with ⟨qt, hqt⟩
      have hqt2 : 2 ≤ qt := by nlinarith only [hqt, hgu, hut, hg_pos]
      nlinarith only [hqt, hqt2]
    have hle : g * (b2.card + 1) ≤ b2.sum := by
      have h1 : g * (b2.card + 1) = g * (b2.erase t).card + 2 * g := by
        rw [← her_c]; ring
      omega
    exact le_trans hle (le_max_left _ _)

/-- Shared `opWB(wp, vp)` pair finisher: handles `b2.sum = ex + c2.sum` via `h2_c2_opwb_eq_to_dir`,
    and otherwise (`b2.sum ≠ ex + c2.sum`) closes directly at `d2 = lo` given the GCD bound (or `b2 = 0`). -/
private lemma h2_c2_opwb_finish_pair {d p q s wp vp w v : ℕ}
    {Lb2 Lc2 : List ℕ} {b1 b2 c1 c2 : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwv_s : wp + vp ≤ s + 6)
    (hwv8 : 8 ≤ w + v)
    (hLb2_2 : ∀ x ∈ Lb2, 2 ≤ x) (hLc2_2 : ∀ z ∈ Lc2, 2 ≤ z)
    (hsum_b : Lb2.sum + wp + w = d) (hsum_c : Lc2.sum + vp + v = d)
    (hlen : Lb2.length + Lc2.length = p + q - 6)
    (hspb : (Lb2 : Multiset ℕ) = b1 + b2) (hspc : (Lc2 : Multiset ℕ) = c1 + c2)
    (hcd2 : b2.card + c2.card = p - 3)
    (hov : max (max (p - 1) ((vp - wp + 1) + 1)) (max (b2.sum + 1) ((vp - wp + 1) + c2.sum + 1)) ≤
      min (p - 1 + (s - (wp - 3))) (min (b2.sum + w - 1) ((vp - wp + 1) + c2.sum + v - 1)))
    (hgcd : b2.sum ≠ (vp - wp + 1) + c2.sum →
      b2 = 0 ∨ (b2 + ((vp - wp + 1) ::ₘ c2)).gcd * (b2.card + ((vp - wp + 1) ::ₘ c2).card) ≤
        max b2.sum ((vp - wp + 1) ::ₘ c2).sum) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ wp ::ₘ (Lb2 : Multiset ℕ) ∧
      fullCycleType Z = v ::ₘ vp ::ₘ (Lc2 : Multiset ℕ) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set ex := vp - wp + 1
  have hb1_2 : ∀ u ∈ b1, 2 ≤ u := fun u hu => hLb2_2 u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inl hu)))
  have hb2_2 : ∀ u ∈ b2, 2 ≤ u := fun u hu => hLb2_2 u (Multiset.mem_coe.mp (hspb ▸ Multiset.mem_add.mpr (Or.inr hu)))
  have hc1_2 : ∀ u ∈ c1, 2 ≤ u := fun u hu => hLc2_2 u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inl hu)))
  have hc2_2 : ∀ u ∈ c2, 2 ≤ u := fun u hu => hLc2_2 u (Multiset.mem_coe.mp (hspc ▸ Multiset.mem_add.mpr (Or.inr hu)))
  have hb_s : b1.sum + b2.sum + wp + w = d := by
    have h1 := congrArg Multiset.sum hspb; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hsum_b; omega
  have hc_s : c1.sum + c2.sum + vp + v = d := by
    have h1 := congrArg Multiset.sum hspc; simp only [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hsum_c; omega
  have hcd1 : b1.card + c1.card = q - 3 := by
    have h1 := congrArg Multiset.card hspb; have h2 := congrArg Multiset.card hspc
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; clear * - h1 h2 hlen hcd2 hq4 hqp; omega
  by_cases heq : b2.sum = ex + c2.sum
  · have hsol := h2_c2_opwb_eq_to_dir (d := d) (f1 := q) (f2 := p) (s := s) (wp := wp) (vp := vp)
      (w := w) (v := v) (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) hwp3 hwp_w hvp_v hwp_lt_vp hwv8
      hb1_2 hb2_2 hc1_2 hc2_2 hcd2 hcd1 heq hb_s hc_s
    refine h2_real_cast rfl (Multiset.cons_swap q p _) ?_ ?_ hsol
    · rw [hspb]
    · rw [hspc]
  · obtain ⟨d2, hd2_def⟩ : ∃ x, x = max (max (p - 1) (ex + 1)) (max (b2.sum + 1) (ex + c2.sum + 1)) := ⟨_, rfl⟩
    rw [← hd2_def] at hov
    have hd1 : p - 1 ≤ d2 := by rw [hd2_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hd2 : d2 ≤ p - 1 + (s - (wp - 3)) := le_trans hov (min_le_left _ _)
    have hw2_lo : 1 ≤ d2 - b2.sum := by
      have h1 : b2.sum + 1 ≤ d2 := by rw [hd2_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      clear * - h1; omega
    have hw2_hi : d2 - b2.sum ≤ w - 1 := by
      have h1 : d2 ≤ b2.sum + w - 1 := le_trans hov (le_trans (min_le_right _ _) (min_le_left _ _))
      clear * - h1; omega
    have hv2_lo : 1 ≤ d2 - (ex + c2.sum) := by
      have h1 : ex + c2.sum + 1 ≤ d2 := by rw [hd2_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      clear * - h1; omega
    have hv2_hi : d2 - (ex + c2.sum) ≤ v - 1 := by
      have h1 : d2 ≤ ex + c2.sum + v - 1 := le_trans hov (le_trans (min_le_right _ _) (min_le_right _ _))
      clear * - h1; omega
    set w2 := d2 - b2.sum
    set v2 := d2 - (ex + c2.sum)
    have hwv_ne : w2 ≠ v2 := by dsimp only [w2, v2]; clear * - hw2_lo hv2_lo heq; omega
    have hw1v1 : 3 ≤ (w - w2) + (v - v2) := by
      by_contra hlt
      have hw1_1 : w - w2 = 1 := by clear * - hlt hw2_hi hv2_hi hwp3 hwp_w hvp_v hwp_lt_vp; omega
      have hv1_1 : v - v2 = 1 := by clear * - hlt hw2_hi hv2_hi hwp3 hwp_w hvp_v hwp_lt_vp; omega
      have hdw : d2 = b2.sum + w - 1 := by dsimp only [w2] at hw1_1; clear * - hw1_1 hw2_lo hw2_hi hwp3 hwp_w; omega
      have hdv : d2 = ex + c2.sum + v - 1 := by dsimp only [v2] at hv1_1; clear * - hv1_1 hv2_lo hv2_hi hvp_v hwp3 hwp_lt_vp; omega
      have hd_or : d2 = p - 1 ∨ d2 = ex + 1 ∨ d2 = b2.sum + 1 ∨ d2 = ex + c2.sum + 1 := by
        rw [hd2_def]; clear * -; omega
      have h2b2 : 2 * b2.card ≤ b2.sum := h2_ms_ge_sum hb2_2
      have h2c2 : 2 * c2.card ≤ c2.sum := h2_ms_ge_sum hc2_2
      rcases hd_or with h | h | h | h
      · clear * - h hdw hdv h2b2 h2c2 hcd2 hwp3 hwp_w hvp_v hwp_lt_vp ex; omega
      · clear * - h hdv hvp_v hwp3 hwp_lt_vp; omega
      · clear * - h hdw hwp3 hwp_w; omega
      · clear * - h hdv hvp_v hwp3 hwp_lt_vp; omega
    have ht2 : HasR1Edge d2 (p - 1) (w2 ::ₘ b2) (v2 ::ₘ ex ::ₘ c2) w2 v2 := by
      rcases hgcd heq with hb0 | hg
      · subst hb0
        have hr := h2_hasR1Edge_h0_star_c (d := d2) (w := w2) (v := v2) (cr := ex ::ₘ c2)
          hw2_lo hv2_lo
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; (dsimp only [ex]; clear * - hwp_lt_vp; omega); exact hc2_2 u hu')
          Multiset.cons_ne_zero
          (by dsimp only [w2]; simp only [Multiset.sum_zero, Nat.sub_zero])
          (by simp only [Multiset.sum_cons, v2]; clear * - hv2_lo; omega)
        rwa [show (ex ::ₘ c2).card + 1 = p - 1 by simp only [Multiset.card_cons, Multiset.card_zero, zero_add] at hcd2 ⊢; clear * - hcd2 hq4 hqp; omega] at hr
      · have hr := hasR1Edge_h0_of_h3_ne (d := d2) (w := w2) (v := v2) (br := b2) (cr := ex ::ₘ c2)
          hw2_lo hv2_lo hwv_ne hb2_2
          (fun u hu => by rcases Multiset.mem_cons.mp hu with rfl | hu'; (dsimp only [ex]; clear * - hwp_lt_vp; omega); exact hc2_2 u hu')
          (by dsimp only [w2]; clear * - hw2_lo; omega) (by simp only [Multiset.sum_cons, v2]; clear * - hv2_lo; omega) hg
        rwa [show b2.card + (ex ::ₘ c2).card + 1 = p - 1 by simp only [Multiset.card_cons]; clear * - hcd2 hq4 hqp; omega] at hr
    have hgl := h2_opWB_glue (d := d) (f1 := q) (f2 := p) (s := s) (x0 := wp) (y0 := vp)
      (w := w) (v := v) (w1 := w - w2) (w2 := w2) (v1 := v - v2) (v2 := v2) (d2 := d2)
      (b1 := b1) (b2 := b2) (c1 := c1) (c2 := c2)
      hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) hwp3 (by clear * - hwp_lt_vp; omega)
      (by clear * - hwv_s hwp3 hwp_lt_vp; omega) hd1 hd2
      (by clear * - hw2_hi hwp3 hwp_w; omega) hw2_lo (by clear * - hv2_hi hvp_v hwp3 hwp_lt_vp; omega) hv2_lo
      (by clear * - hw2_hi hwp3 hwp_w; omega) (by clear * - hv2_hi hvp_v hwp3 hwp_lt_vp; omega) hw1v1
      (fun u hu => by have h1 := hb1_2 u hu; clear * - h1; omega) (fun u hu => by have h1 := hc1_2 u hu; clear * - h1; omega)
      (by dsimp only [w2]; clear * - hb_s hw2_hi hw2_lo hwp3 hwp_w; omega)
      (by dsimp only [v2, ex]; clear * - hc_s hv2_hi hv2_lo hvp_v hwp3 hwp_lt_vp; omega)
      hcd1 ht2
    refine h2_real_cast rfl (Multiset.cons_swap q p _) ?_ ?_ hgl
    · rw [hspb]
    · rw [hspc]

/-- Finishes the `bf = {a0}, cf = {b0}` double-crossing-gap case of `B_ALLW` via `h2_c2_opWB_crossing`. -/
private lemma h2_c2_allw_opwb_finish {d p q s M y a0 b0 vp w v rb : ℕ} {Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (_hsc : Lc.Pairwise (· ≤ ·)) (_hLc_ne : Lc ≠ [])
    (hrb1 : 1 ≤ rb) (hw3 : 3 ≤ w) (hw_lt_vp : w < vp) (hvp_v : vp ≤ v) (hwv9 : 9 ≤ w + v)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (ha0b0 : (a0 = M ∧ b0 = y) ∨ (a0 = y ∧ b0 = M))
    (ha0_lt_w : a0 < w) (hb0_le_vp : b0 ≤ vp)
    (hLc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z)
    (hvp_in_c : vp ∈ b0 ::ₘ (Lc : Multiset ℕ))
    (hb_nc : ∃ u ∈ (w ::ₘ a0 ::ₘ Multiset.replicate rb w), ∃ t ∈ (w ::ₘ a0 ::ₘ Multiset.replicate rb w), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ b0 ::ₘ (Lc : Multiset ℕ)), ∃ t ∈ (v ::ₘ b0 ::ₘ (Lc : Multiset ℕ)), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ a0 ::ₘ Multiset.replicate rb w), ∃ t ∈ (w ::ₘ a0 ::ₘ Multiset.replicate rb w), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ b0 ::ₘ (Lc : Multiset ℕ)), ∃ t ∈ (v ::ₘ b0 ::ₘ (Lc : Multiset ℕ)), u + 2 ≤ t))
    (hb_sum : a0 + rb * w + w = d) (hc_sum : b0 + Lc.sum + v = d)
    (hcard : rb + Lc.length = p + q - 6) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (a0 ::ₘ Multiset.replicate rb w) ∧
      fullCycleType Z = v ::ₘ (b0 ::ₘ (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  have hM_le_a0 : M ≤ a0 := by rcases ha0b0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hM_le_b0 : M ≤ b0 := by rcases ha0b0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- Construct sorted Lb2 = a0 :: List.replicate (rb - 1) w and sorted Lc2 = (b0 :: Lc).erase vp.
  set Lb2 : List ℕ := a0 :: List.replicate (rb - 1) w
  have hLb2_sort : Lb2.Pairwise (· ≤ ·) := by
    simp only [Lb2, List.pairwise_cons]
    refine ⟨fun x hx => by rw [List.mem_replicate.mp hx |>.2]; omega, ?_⟩
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hLb2_ms : (a0 ::ₘ Multiset.replicate rb w) = w ::ₘ (Lb2 : Multiset ℕ) := by
    have hr : rb = (rb - 1) + 1 := by omega
    conv_lhs => rw [hr, Multiset.replicate_succ]
    change a0 ::ₘ w ::ₘ Multiset.replicate (rb - 1) w = w ::ₘ a0 ::ₘ (List.replicate (rb - 1) w : Multiset ℕ)
    rw [Multiset.coe_replicate, Multiset.cons_swap]
  have hLb2_b : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ w := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [(List.mem_replicate.mp hx').2]; omega
  have hLb2_M : ∀ x ∈ Lb2, M ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'; exact hM_le_a0
    rw [(List.mem_replicate.mp hx').2]; omega
  have hLb2_sum : Lb2.sum + w + w = d := by
    have : Lb2.sum = a0 + (rb - 1) * w := by simp [Lb2, List.sum_replicate, smul_eq_mul]
    have hmul : (rb - 1) * w + w = rb * w := by
      calc (rb - 1) * w + w = ((rb - 1) + 1) * w := by ring
        _ = rb * w := by congr 1; omega
    omega
  have hLb2_len : Lb2.length = rb := by simp [Lb2]; omega
  -- Extract sorted Lc2 from (b0 :: Lc).erase vp!
  have hLc0_ex : ∃ Lc0 : List ℕ, Lc0.Pairwise (· ≤ ·) ∧ (Lc0 : Multiset ℕ) = b0 ::ₘ (Lc : Multiset ℕ) :=
    ⟨(b0 ::ₘ (Lc : Multiset ℕ)).sort (· ≤ ·), Multiset.pairwise_sort _ _, Multiset.sort_eq _ _⟩
  rcases hLc0_ex with ⟨Lc0, hLc0_sort, hLc0_eq⟩
  have hvp_mem_Lc0 : vp ∈ Lc0 := Multiset.mem_coe.mp (hLc0_eq.symm ▸ hvp_in_c)
  rcases h2_sorted_erase hLc0_sort hvp_mem_Lc0 with ⟨Lc2, hLc2_sort, hLc2_eq, hLc2_len, hLc2_sum, hLc2_sub⟩
  have hLc2_ms : (b0 ::ₘ (Lc : Multiset ℕ)) = vp ::ₘ (Lc2 : Multiset ℕ) := by rw [← hLc0_eq, hLc2_eq]
  have hLc2_M : ∀ z ∈ Lc2, M ≤ z := fun z hz => by
    have hm : z ∈ b0 ::ₘ (Lc : Multiset ℕ) := hLc2_ms ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hz)
    rcases Multiset.mem_cons.mp hm with rfl | hm'; exact hM_le_b0; exact (hLc_b z (Multiset.mem_coe.mp hm')).1
  have hLc2_b : ∀ z ∈ Lc2, 2 ≤ z ∧ z ≤ vp := fun z hz => by
    have hm : z ∈ b0 ::ₘ (Lc : Multiset ℕ) := hLc2_ms ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hz)
    rcases Multiset.mem_cons.mp hm with rfl | hm'
    · exact ⟨by omega, hb0_le_vp⟩
    · exact ⟨by have := (hLc_b z (Multiset.mem_coe.mp hm')).1; omega, (hLc_b z (Multiset.mem_coe.mp hm')).2⟩
  have hLc2_len_eq : Lc2.length = Lc.length := by
    have h1 := congrArg Multiset.card hLc2_ms; simp only [Multiset.card_cons, Multiset.coe_card] at h1; omega
  have hLc2_sum_eq : Lc2.sum + vp + v = d := by
    have h1 := congrArg Multiset.sum hLc2_ms; simp only [Multiset.sum_cons, Multiset.sum_coe] at h1; omega
  have hwv_s : w + vp ≤ s + 6 :=
    h2_c2_wp_vp_le_s hpqs (fun x hx => (hLb2_b x hx).1) (fun z hz => (hLc2_b z hz).1) le_rfl hvp_v hLb2_sum hLc2_sum_eq (by omega)
  have hLb2_nc : ∃ x ∈ Lb2 ++ [w], x < w := ⟨a0, List.mem_append_left _ List.mem_cons_self, ha0_lt_w⟩
  have hLc2_nc : ∃ z ∈ Lc2 ++ [vp], z < v := by
    rcases hc_nc with ⟨u, hu, t, ht, hut⟩
    have ht_le : t ≤ v := by
      rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
      rw [hLc2_ms] at ht'; rcases Multiset.mem_cons.mp ht' with rfl | ht''; exact hvp_v
      exact le_trans (hLc2_b t (Multiset.mem_coe.mp ht'')).2 hvp_v
    rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
    rw [hLc2_ms] at hu'
    rcases Multiset.mem_cons.mp hu' with hu_eq | hu''
    · exact ⟨u, by rw [hu_eq]; simp, by omega⟩
    · exact ⟨u, List.mem_append_left _ (Multiset.mem_coe.mp hu''), by omega⟩
  have hsp2_2 : (∃ x ∈ Lb2 ++ [w], x + 2 ≤ w) ∨ (∃ z ∈ Lc2 ++ [vp], z + 2 ≤ v) := by
    rcases hsp2 with ⟨u, hu, t, ht, hut⟩ | ⟨u, hu, t, ht, hut⟩
    · left
      have ht_le : t ≤ w := by
        rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
        rw [hLb2_ms] at ht'; rcases Multiset.mem_cons.mp ht' with rfl | ht''; exact le_rfl
        exact (hLb2_b t (Multiset.mem_coe.mp ht'')).2
      rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
      rw [hLb2_ms] at hu'
      rcases Multiset.mem_cons.mp hu' with hu_eq | hu''
      · exact ⟨u, by rw [hu_eq]; simp, by omega⟩
      · exact ⟨u, List.mem_append_left _ (Multiset.mem_coe.mp hu''), by omega⟩
    · right
      have ht_le : t ≤ v := by
        rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
        rw [hLc2_ms] at ht'; rcases Multiset.mem_cons.mp ht' with rfl | ht''; exact hvp_v
        exact le_trans (hLc2_b t (Multiset.mem_coe.mp ht'')).2 hvp_v
      rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
      rw [hLc2_ms] at hu'
      rcases Multiset.mem_cons.mp hu' with hu_eq | hu''
      · exact ⟨u, by rw [hu_eq]; simp, by omega⟩
      · exact ⟨u, List.mem_append_left _ (Multiset.mem_coe.mp hu''), by omega⟩
  -- Run h2_c2_opWB_crossing at f2 = p!
  rcases h2_c2_opWB_crossing hq4 hqp hs1 hpqs hLb2_sort hLc2_sort hLb2_b hLc2_b hw3 le_rfl hvp_v
      hw_lt_vp hwv_s hLb2_nc hLc2_nc hsp2_2 hLb2_sum hLc2_sum_eq (by omega) with ⟨k, hkl, hkh, hov_k⟩
  set ex := vp - w + 1
  set kc := p - 3 - k
  set Dlo := max (p - 1) (ex + 1)
  set Dhi := p - 1 + (s - (w - 3))
  have hk_le : k ≤ Lb2.length := le_trans hkh (min_le_left _ _)
  have hkc_le : kc ≤ Lc2.length := by have := le_trans (le_max_right _ _) hkl; omega
  have hkkc : k + kc = p - 3 := by have := le_trans hkh (min_le_right _ _); omega
  have hfin : ∀ (b1 b2 c1 c2 : Multiset ℕ),
      (Lb2 : Multiset ℕ) = b1 + b2 → (Lc2 : Multiset ℕ) = c1 + c2 →
      b2.card + c2.card = p - 3 →
      max Dlo (max (b2.sum + 1) (ex + c2.sum + 1)) ≤ min Dhi (min (b2.sum + w - 1) (ex + c2.sum + v - 1)) →
      (b2.sum ≠ ex + c2.sum →
        b2 = 0 ∨ (b2 + (ex ::ₘ c2)).gcd * (b2.card + (ex ::ₘ c2).card) ≤ max b2.sum (ex ::ₘ c2).sum) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (a0 ::ₘ Multiset.replicate rb w) ∧
        fullCycleType Z = v ::ₘ (b0 ::ₘ (Lc : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z := fun b1 b2 c1 c2 hsb' hsc' hcd' hov' hgcd' => by
    rw [hLb2_ms, hLc2_ms]
    exact h2_c2_opwb_finish_pair hq4 hqp hs1 hpqs hw3 le_rfl hvp_v hw_lt_vp hwv_s (by omega)
      (fun x hx => (hLb2_b x hx).1) (fun z hz => (hLc2_b z hz).1)
      hLb2_sum hLc2_sum_eq (by omega) hsb' hsc' hcd' hov' hgcd'
  -- Helper: any c2 of Lc2 has at most one element < v - 2 (namely b0)!
  have hLc2_ge_v2_except_b0 : ∀ z ∈ Lc2, z ≠ b0 → v - 2 ≤ z := fun z hz hzb => by
    have hm : z ∈ b0 ::ₘ (Lc : Multiset ℕ) := hLc2_ms ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hz)
    rcases Multiset.mem_cons.mp hm with rfl | hm'
    · exact absurd rfl hzb
    · exact hLc_ge z (Multiset.mem_coe.mp hm')
  have hLc2_count_lt : ∀ (c2 : Multiset ℕ), c2 ≤ (Lc2 : Multiset ℕ) →
      (∀ z ∈ c2, v - 2 ≤ z) ∨ (b0 ∈ c2 ∧ ∀ z ∈ c2.erase b0, v - 2 ≤ z) := by
    intro c2 hc2le
    by_cases hall : ∀ z ∈ c2, v - 2 ≤ z
    · exact Or.inl hall
    · right
      push Not at hall
      rcases hall with ⟨u, hu, hult⟩
      have hu_eq : u = b0 := by
        by_contra hne
        have := hLc2_ge_v2_except_b0 u (Multiset.mem_coe.mp (Multiset.mem_of_le hc2le hu)) hne; omega
      subst u
      refine ⟨hu, fun z hz => ?_⟩
      by_contra hlt
      have hz_in_c2 : z ∈ c2 := (Multiset.cons_erase hu) ▸ Multiset.mem_cons_of_mem hz
      have hz_eq : z = b0 := by
        by_contra hne
        have := hLc2_ge_v2_except_b0 z (Multiset.mem_coe.mp (Multiset.mem_of_le hc2le hz_in_c2)) hne; omega
      subst z
      have hcnt2 : 2 ≤ c2.count b0 := by
        have h1 : b0 ::ₘ b0 ::ₘ (c2.erase b0).erase b0 = c2 := by
          rw [Multiset.cons_erase hz, Multiset.cons_erase hu]
        have h2 := congrArg (Multiset.count b0) h1
        simp only [Multiset.count_cons_self] at h2; omega
      have hcnt_Lc0 : c2.count b0 ≤ (b0 ::ₘ (Lc : Multiset ℕ)).count b0 := by
        have h1 := Multiset.le_iff_count.mp hc2le b0
        have h2 : (Lc2 : Multiset ℕ) ≤ b0 ::ₘ (Lc : Multiset ℕ) := by
          rw [hLc2_ms]; exact Multiset.le_cons_self _ _
        exact le_trans h1 (Multiset.le_iff_count.mp h2 b0)
      have hb0_not_Lc : b0 ∉ Lc := fun hbL => by have := hLc_ge b0 hbL; omega
      have hcnt_1 : (b0 ::ₘ (Lc : Multiset ℕ)).count b0 = 1 := by
        rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr (by simpa using hb0_not_Lc)]
      omega
  -- Helper: given c2 with (b2_min, c2) overlapping and k ≥ 1, close via GCD!
  have hsolve_bmin : ∀ (c1 c2 : Multiset ℕ), 1 ≤ k →
      (Lc2 : Multiset ℕ) = c1 + c2 → c2.card = kc →
      max Dlo (max (minSum Lb2 k + 1) (ex + c2.sum + 1)) ≤
        min Dhi (min (minSum Lb2 k + w - 1) (ex + c2.sum + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (a0 ::ₘ Multiset.replicate rb w) ∧
        fullCycleType Z = v ::ₘ (b0 ::ₘ (Lc : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z := by
    intro c1 c2 hk1 hsc' hc2c hov'
    set b2 : Multiset ℕ := a0 ::ₘ Multiset.replicate (k - 1) w
    set b1 : Multiset ℕ := Multiset.replicate (rb - k) w
    have hspb' : (Lb2 : Multiset ℕ) = b1 + b2 := by
      change a0 ::ₘ (List.replicate (rb - 1) w : Multiset ℕ) = Multiset.replicate (rb - k) w + (a0 ::ₘ Multiset.replicate (k - 1) w)
      rw [Multiset.coe_replicate, Multiset.add_cons, ← Multiset.replicate_add]
      congr 2; clear * - hk1 hk_le hLb2_len; omega
    have hb2c : b2.card = k := by simp [b2]; clear * - hk1; omega
    have hb2s : b2.sum = minSum Lb2 k := by
      have htake : Lb2.take k = a0 :: List.replicate (k - 1) w := by
        obtain ⟨k', hk'⟩ : ∃ m, k = m + 1 := ⟨k - 1, by clear * - hk1; omega⟩
        rw [hk']; simp [Lb2, List.take_replicate]; clear * - hk' hk_le hLb2_len; omega
      simp [b2, minSum, htake, Multiset.sum_replicate, List.sum_replicate, smul_eq_mul]
    rw [← hb2s] at hov'
    refine hfin b1 b2 c1 c2 hspb' hsc' (by clear * - hb2c hc2c hkkc; omega) hov' (fun hne => Or.inr ?_)
    set g := (b2 + (ex ::ₘ c2)).gcd
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _)))) (by clear * - hw3 hw_lt_vp; omega)
    have ha0_in : a0 ∈ b2 := Multiset.mem_cons_self _ _
    have hg_a0 : g ∣ a0 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl ha0_in))
    have hg_ex : g ∣ ex := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _)))
    by_cases hkc0 : kc = 0
    · have hc20 : c2 = 0 := Multiset.card_eq_zero.mp (by clear * - hc2c hkc0; omega)
      subst hc20
      have hnc : b2.card = 1 ∨ ∃ u ∈ b2, ∃ t ∈ b2, u < t := by
        by_cases h1 : k = 1
        · left; clear * - hb2c h1; omega
        · right
          exact ⟨a0, ha0_in, w, Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hk1 h1; omega, rfl⟩), ha0_lt_w⟩
      have h := h2_gcd_nonconst_or_card1 (b2 := b2) (ex := ex) (by clear * - hb2c hk1; omega) (by clear * - hw3 hw_lt_vp; omega)
        (fun x hx => (hLb2_b x (Multiset.mem_coe.mp (hspb' ▸ Multiset.mem_add.mpr (Or.inr hx)))).1)
        (by simpa using hne) hnc
      dsimp only [g]
      simpa only [Multiset.cons_zero, Multiset.card_singleton, Multiset.sum_singleton] using h
    · -- kc ≥ 1: handle 2 * g ≤ M first.
      by_cases h2gM : 2 * g ≤ M
      · -- Prove directly from the 2 * g ≤ M bound (avoiding dummy d)!
        have hgb : M * b2.card ≤ b2.sum := h2_ms_ge_sum (fun x hx => hLb2_M x (Multiset.mem_coe.mp (hspb' ▸ Multiset.mem_add.mpr (Or.inr hx))))
        have hgc : M * c2.card ≤ c2.sum := h2_ms_ge_sum (fun z hz => hLc2_M z (Multiset.mem_coe.mp (hsc' ▸ Multiset.mem_add.mpr (Or.inr hz))))
        have hg_ex_le : g ≤ ex := Nat.le_of_dvd (by clear * - hw3 hw_lt_vp; omega) hg_ex
        have hmul : 2 * (g * (b2.card + c2.card)) ≤ M * (b2.card + c2.card) := by
          calc 2 * (g * (b2.card + c2.card)) = (2 * g) * (b2.card + c2.card) := by ring
            _ ≤ M * (b2.card + c2.card) := Nat.mul_le_mul_right _ h2gM
        have h2tot : 2 * (g * (b2.card + (ex ::ₘ c2).card)) ≤ b2.sum + (ex ::ₘ c2).sum + g := by
          simp only [Multiset.card_cons, Multiset.sum_cons]
          have h1 : 2 * (g * (b2.card + (c2.card + 1))) = 2 * (g * (b2.card + c2.card)) + 2 * g := by ring
          have hMsum : M * (b2.card + c2.card) ≤ b2.sum + c2.sum := by rw [Nat.mul_add]; clear * - hgb hgc; omega
          clear * - h1 hmul hMsum hg_ex_le; omega
        have hg_dvd_b : g ∣ b2.sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
        have hg_dvd_c : g ∣ (ex ::ₘ c2).sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu)))
        rcases hg_dvd_b with ⟨A, hA⟩
        rcases hg_dvd_c with ⟨B, hB⟩
        have hne_AB : A ≠ B := by intro h; subst h; rw [Multiset.sum_cons] at hB; clear * - hA hB hne; omega
        have h2le : 2 * (b2.card + (ex ::ₘ c2).card) ≤ A + B + 1 := by
          apply Nat.le_of_mul_le_mul_left _ hg_pos
          have h1 : g * (2 * (b2.card + (ex ::ₘ c2).card)) = 2 * (g * (b2.card + (ex ::ₘ c2).card)) := by ring
          have h2 : g * (A + B + 1) = g * A + g * B + g := by ring
          rw [h1, h2, ← hA, ← hB]; exact h2tot
        rw [hA, hB]
        rcases le_total A B with h | h
        · exact le_trans (Nat.mul_le_mul_left g (by clear * - h h2le hne_AB; omega)) (le_max_right _ _)
        · exact le_trans (Nat.mul_le_mul_left g (by clear * - h h2le hne_AB; omega)) (le_max_left _ _)
      · -- ¬ (2 * g ≤ M): split on k = 1 vs k ≥ 2.
        have hc2_le : c2 ≤ (Lc2 : Multiset ℕ) := by rw [hsc']; exact Multiset.le_add_left _ _
        have hsum2g_ok : 2 * g * (b2.card + c2.card) ≤ b2.sum + (ex + c2.sum) →
            g * (b2.card + (ex ::ₘ c2).card) ≤ max b2.sum (ex ::ₘ c2).sum := by
          intro h2s
          have hg_dvd_b : g ∣ b2.sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
          have hg_dvd_c : g ∣ (ex ::ₘ c2).sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu)))
          rcases hg_dvd_b with ⟨A, hA⟩
          rcases hg_dvd_c with ⟨B, hB⟩
          have hne_AB : A ≠ B := by intro h; subst h; rw [Multiset.sum_cons] at hB; clear * - hA hB hne; omega
          have h2le : 2 * (b2.card + c2.card) ≤ A + B := by
            apply Nat.le_of_mul_le_mul_left _ hg_pos
            have h1 : g * (2 * (b2.card + c2.card)) = 2 * g * (b2.card + c2.card) := by ring
            have h2 : g * (A + B) = g * A + g * B := by ring
            have hB' : g * B = ex + c2.sum := by rw [← hB, Multiset.sum_cons]
            rw [h1, h2, ← hA, hB']; exact h2s
          rw [hA, hB]
          rcases le_total A B with h | h
          · exact le_trans (Nat.mul_le_mul_left g (by simp only [Multiset.card_cons]; clear * - h h2le hne_AB; omega)) (le_max_right _ _)
          · exact le_trans (Nat.mul_le_mul_left g (by simp only [Multiset.card_cons]; clear * - h h2le hne_AB; omega)) (le_max_left _ _)
        have h_all_v2_ge2g : ∀ (h2gw : 2 * g ≤ w), (∀ z ∈ c2, v - 2 ≤ z) →
            2 * g * (b2.card + c2.card) ≤ b2.sum + (ex + c2.sum) := by
          intro h2gw hall
          have hge_c : (2 * g) * c2.card ≤ c2.sum := h2_ms_ge_sum (fun z hz => by
            have hzv : v - 2 ≤ z := hall z hz
            have hz2 := (hLc2_b z (Multiset.mem_coe.mp (hsc' ▸ Multiset.mem_add.mpr (Or.inr hz)))).1
            have hgz : g ∣ z := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
            rcases hgz with ⟨qz, hqz⟩
            have hqz2 : 2 ≤ qz := by
              by_contra hlt
              have hqz1 : qz = 1 := by nlinarith only [hqz, hz2, hlt]
              have hzg : z = g := by nlinarith only [hqz, hqz1]
              clear * - hzg hz2 hzv h2gw hw_lt_vp hvp_v; omega
            nlinarith only [hqz, hqz2])
          have hga0 : g ≤ a0 := Nat.le_of_dvd (by clear * - hM_le_a0 hM2; omega) hg_a0
          have hgex : g ≤ ex := Nat.le_of_dvd (by clear * - hw3 hw_lt_vp; omega) hg_ex
          have hsum_b : g + (k - 1) * (2 * g) ≤ b2.sum := by
            have h1 : b2.sum = a0 + (k - 1) * w := by simp [b2, Multiset.sum_replicate, smul_eq_mul]
            have h2 : (k - 1) * (2 * g) ≤ (k - 1) * w := Nat.mul_le_mul_left (k - 1) h2gw
            clear * - h1 h2 hga0; omega
          have hmul_eq : 2 * g * (b2.card + c2.card) = (g + (k - 1) * (2 * g)) + g + (2 * g) * c2.card := by
            rw [hb2c]
            obtain ⟨k', hk'⟩ : ∃ m, k = m + 1 := ⟨k - 1, by clear * - hk1; omega⟩
            rw [hk']; simp; ring
          clear * - hmul_eq hsum_b hgex hge_c; omega
        by_cases hk2 : 2 ≤ k
        · have hw_in_b2 : w ∈ b2 := Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by clear * - hk2; omega, rfl⟩)
          have hg_w : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in_b2))
          have h2g_w : 2 * g ≤ w := by
            rcases hg_w with ⟨qw, hqw⟩
            have hga0 : g ≤ a0 := Nat.le_of_dvd (by clear * - hM_le_a0 hM2; omega) hg_a0
            have hqw2 : 2 ≤ qw := by nlinarith only [hqw, hga0, ha0_lt_w, hg_pos]
            nlinarith only [hqw, hqw2]
          rcases hLc2_count_lt c2 hc2_le with hall | ⟨hb0_in_c2, her_v2⟩
          · exact hsum2g_ok (h_all_v2_ge2g h2g_w hall)
          · exfalso
            have h2g_le : 2 * g ≤ M := by
              rcases ha0b0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2_two_mul_gcd_le_of_nondiv hM2 (Multiset.mem_add.mpr (Or.inl ha0_in))
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb0_in_c2))) hndvd
              · exact h2_two_mul_gcd_le_of_nondiv hM2
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb0_in_c2)))
                  (Multiset.mem_add.mpr (Or.inl ha0_in)) hndvd
            exact h2gM h2g_le
        · -- k = 1, b2 = {a0}, kc ≥ 1!
          have hk_eq1 : k = 1 := by clear * - hk1 hk2; omega
          have hb2_eq : b2 = {a0} := by simp [b2, hk_eq1]
          have hb2_s : b2.sum = a0 := by rw [hb2_eq, Multiset.sum_singleton]
          rcases hLc2_count_lt c2 hc2_le with hall | ⟨hb0_in_c2, _⟩
          · -- Every z ∈ c2 satisfies v - 2 ≤ z!
            have hg_le_a0 : g ≤ a0 := Nat.le_of_dvd (by clear * - hM_le_a0 hM2; omega) hg_a0
            have h2g_le_z : ∀ z ∈ c2, 2 * g ≤ z := fun z hz => by
              have hzv : v - 2 ≤ z := hall z hz
              have hgz : g ∣ z := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
              rcases hgz with ⟨qz, hqz⟩
              have hz2 := (hLc2_b z (Multiset.mem_coe.mp (hsc' ▸ Multiset.mem_add.mpr (Or.inr hz)))).1
              have hlt_z : g < z := by
                by_contra hge
                have heq_z : z = g := by have h1 := Nat.le_of_dvd (by clear * - hz2; omega) ⟨qz, hqz⟩; clear * - h1 hge; omega
                have hvv : v = w + 1 := by clear * - hzv heq_z hg_le_a0 ha0_lt_w hw_lt_vp hvp_v; omega
                have hvp_eq : vp = w + 1 := by clear * - hvv hw_lt_vp hvp_v; omega
                have hex_eq2 : ex = 2 := by dsimp only [ex]; clear * - hvp_eq hw3; omega
                have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) (hex_eq2 ▸ hg_ex)
                have hw_le3 : w ≤ 3 := by clear * - hzv hvv heq_z hg_le2; omega
                clear * - hw_le3 hvv hwv9; omega
              have hqz2 : 2 ≤ qz := by nlinarith only [hqz, hlt_z, hg_pos]
              nlinarith only [hqz, hqz2]
            have hgc2 : (2 * g) * c2.card ≤ c2.sum := h2_ms_ge_sum h2g_le_z
            have hgex : g ≤ ex := Nat.le_of_dvd (by clear * - hw3 hw_lt_vp; omega) hg_ex
            have h2s : 2 * g * (b2.card + c2.card) ≤ b2.sum + (ex + c2.sum) := by
              have h1 : 2 * g * (b2.card + c2.card) = g + g + (2 * g) * c2.card := by rw [hb2c, hk_eq1]; ring
              clear * - h1 hb2_s hg_le_a0 hgex hgc2; omega
            exact hsum2g_ok h2s
          · exfalso
            have h2g_le : 2 * g ≤ M := by
              rcases ha0b0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2_two_mul_gcd_le_of_nondiv hM2 (Multiset.mem_add.mpr (Or.inl ha0_in))
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb0_in_c2))) hndvd
              · exact h2_two_mul_gcd_le_of_nondiv hM2
                  (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb0_in_c2)))
                  (Multiset.mem_add.mpr (Or.inl ha0_in)) hndvd
            exact h2gM h2g_le
  -- Now dispatch k = 0 vs k ≥ 1!
  by_cases hk0 : k = 0
  · rcases h2_minSum_split Lc2 hkc_le with ⟨c1, c2, hsc', hc2c, hc2s⟩
    have hmn0 : minSum Lb2 k = 0 := by rw [hk0]; simp [minSum]
    have hmx0 : maxSum Lb2 k = 0 := by rw [hk0]; simp [maxSum]
    simp only [hmn0, hmx0, zero_add] at hov_k
    have hLc2_gap : maxGapOk (v - 2) Lc2 := fun i hi => by
      have h1 := (hLc2_b (Lc2[i]'(by omega)) (List.getElem_mem (by omega))).1
      have h2 := (hLc2_b (Lc2[i + 1]'hi) (List.getElem_mem hi)).2; omega
    have hDlo_le_Dhi : Dlo ≤ Dhi := le_trans (le_max_left _ _) (le_trans hov_k (min_le_left _ _))
    have hDlo_w : Dlo ≤ w - 1 := le_trans (le_max_left _ _) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hDlo_c : Dlo ≤ ex + maxSum Lc2 kc + v - 1 :=
      le_trans (le_max_left _ _) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hc_lo_hi : ex + minSum Lc2 kc + 1 ≤ min Dhi (w - 1) :=
      le_min (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (min_le_left _ _)))
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hd_lo_le : max Dlo 1 ≤ min Dhi (w - 1) :=
      max_le (le_min hDlo_le_Dhi hDlo_w) (le_min (by omega) (by omega))
    -- Pick c2 via discrete_ivt_sorted to overlap [max Dlo 1, min Dhi (w - 1)]!
    by_cases hhit_mn : max Dlo 1 ≤ ex + minSum Lc2 kc + v - 1
    · refine hfin (Lb2 : Multiset ℕ) 0 c1 c2 (by simp) hsc' (by simp only [Multiset.card_zero, zero_add]; omega) ?_ (fun _ => Or.inl rfl)
      simp only [Multiset.sum_zero, zero_add, hc2s]
      exact max_le (le_min hDlo_le_Dhi (le_min hDlo_w (by clear * - hhit_mn; omega)))
        (max_le (le_min (by clear * - hDlo_le_Dhi hw3; omega) (le_min (by clear * - hw3; omega) (by clear * - hw3 hw_lt_vp hvp_v; omega)))
          (le_min (le_trans hc_lo_hi (min_le_left _ _)) (le_min (le_trans hc_lo_hi (min_le_right _ _)) (by clear * - hw3 hw_lt_vp hvp_v; omega))))
    · have htgt_lo : minSum Lc2 kc ≤ max Dlo 1 - ex - 1 := by omega
      have htgt_hi : max Dlo 1 - ex - (v - 1) ≤ maxSum Lc2 kc := by omega
      rcases discrete_ivt_sorted hLc2_sort hLc2_gap hkc_le (by omega) htgt_lo htgt_hi
          (Or.inr (Or.inr (by omega))) with
        ⟨c2', c1', hsc'', hc2'c, hc2's1, hc2's2⟩
      refine hfin (Lb2 : Multiset ℕ) 0 c1' c2' (by simp) (by rw [hsc'', add_comm]) (by simp only [Multiset.card_zero, zero_add]; omega) ?_ (fun _ => Or.inl rfl)
      simp only [Multiset.sum_zero, zero_add]
      have h1 : ex + c2'.sum + 1 ≤ min Dhi (w - 1) := by
        have : c2'.sum ≤ max Dlo 1 - ex - 1 := by omega
        omega
      exact max_le (le_min hDlo_le_Dhi (le_min hDlo_w (by omega)))
        (max_le (le_min (by omega) (le_min (by omega) (by omega)))
          (le_min (le_trans h1 (min_le_left _ _)) (le_min (le_trans h1 (min_le_right _ _)) (by omega))))
  · have hk1 : 1 ≤ k := by omega
    have hDlo_le_Dhi : Dlo ≤ Dhi := le_trans (le_max_left _ _) (le_trans hov_k (min_le_left _ _))
    have hmnb_le : minSum Lb2 k ≤ maxSum Lb2 k := minSum_le_maxSum hLb2_sort hk_le
    have hmnc_le : minSum Lc2 kc ≤ maxSum Lc2 kc := minSum_le_maxSum hLc2_sort hkc_le
    have hLc2_gap : maxGapOk (v - 2) Lc2 := fun i hi => by
      have h1 := (hLc2_b (Lc2[i]'(by omega)) (List.getElem_mem (by omega))).1
      have h2 := (hLc2_b (Lc2[i + 1]'hi) (List.getElem_mem hi)).2; omega
    by_cases hbmin_ov : max Dlo (max (minSum Lb2 k + 1) (ex + minSum Lc2 kc + 1)) ≤
        min Dhi (min (minSum Lb2 k + w - 1) (ex + maxSum Lc2 kc + v - 1))
    · -- b2_min overlaps [ex + minSum, ex + maxSum + v - 1]! Pick c2 via min or IVT!
      by_cases hcmin_ov : max Dlo (max (minSum Lb2 k + 1) (ex + minSum Lc2 kc + 1)) ≤
          min Dhi (min (minSum Lb2 k + w - 1) (ex + minSum Lc2 kc + v - 1))
      · rcases h2_minSum_split Lc2 hkc_le with ⟨c1, c2, hsc', hc2c, hc2s⟩
        rw [← hc2s] at hcmin_ov
        exact hsolve_bmin c1 c2 hk1 hsc' hc2c hcmin_ov
      · -- ex + minSum Lc2 kc + v - 1 < max Dlo (minSum Lb2 k + 1)!
        obtain ⟨L, hL_def⟩ : ∃ x, x = max Dlo (minSum Lb2 k + 1) := ⟨_, rfl⟩
        have hL_b : Dlo ≤ L ∧ minSum Lb2 k + 1 ≤ L ∧ (L = Dlo ∨ L = minSum Lb2 k + 1) := by
          rw [hL_def]; exact ⟨le_max_left _ _, le_max_right _ _, by omega⟩
        have hL_le : L ≤ min Dhi (min (minSum Lb2 k + w - 1) (ex + maxSum Lc2 kc + v - 1)) := by
          rw [hL_def]
          exact max_le (le_min (le_trans (le_max_left _ _) (le_trans hbmin_ov (min_le_left _ _)))
            (le_min (le_trans (le_max_left _ _) (le_trans hbmin_ov (le_trans (min_le_right _ _) (min_le_left _ _))))
              (le_trans (le_max_left _ _) (le_trans hbmin_ov (le_trans (min_le_right _ _) (min_le_right _ _))))))
            (le_min (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hbmin_ov (min_le_left _ _)))
              (le_min (by clear * - hw3; omega)
                (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hbmin_ov (le_trans (min_le_right _ _) (min_le_right _ _))))))
        have hL1 : L ≤ Dhi := le_trans hL_le (min_le_left _ _)
        have hL2 : L ≤ minSum Lb2 k + w - 1 := le_trans hL_le (le_trans (min_le_right _ _) (min_le_left _ _))
        have hL3 : L ≤ ex + maxSum Lc2 kc + v - 1 := le_trans hL_le (le_trans (min_le_right _ _) (min_le_right _ _))
        have hL_gt : ex + minSum Lc2 kc + v - 1 < L := by
          by_contra hge
          have h1 : ex + minSum Lc2 kc + 1 ≤ min Dhi (minSum Lb2 k + w - 1) :=
            le_min (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hbmin_ov (min_le_left _ _)))
              (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hbmin_ov (le_trans (min_le_right _ _) (min_le_left _ _))))
          exact hcmin_ov (max_le (le_min (le_trans hL_b.1 hL1) (le_min (le_trans hL_b.1 hL2) (by clear * - hL_b hge; omega)))
            (max_le (le_min (le_trans hL_b.2.1 hL1) (le_min (by clear * - hw3; omega) (by clear * - hL_b hge; omega)))
              (le_min (le_trans h1 (min_le_left _ _)) (le_min (le_trans h1 (min_le_right _ _)) (by clear * - hw3 hw_lt_vp hvp_v; omega)))))
        rcases discrete_ivt_sorted hLc2_sort hLc2_gap hkc_le (A := L - ex - (v - 1)) (B := L - ex - 1)
            (by clear * - hw3 hw_lt_vp hvp_v; omega)
            (by clear * - hL_gt hw3 hw_lt_vp hvp_v; omega)
            (by clear * - hL3 hw3 hw_lt_vp hvp_v; omega)
            (Or.inr (Or.inr (by clear * - hL_gt hw3 hw_lt_vp hvp_v; omega))) with ⟨c2', c1', hsc'', hc2'c, hc2's1, hc2's2⟩
        have hov_c2' : max Dlo (max (minSum Lb2 k + 1) (ex + c2'.sum + 1)) ≤
            min Dhi (min (minSum Lb2 k + w - 1) (ex + c2'.sum + v - 1)) := by
          have hex_lt_L : ex + 1 ≤ L := by clear * - hL_gt hw3 hw_lt_vp hvp_v; omega
          have h3 : ex + c2'.sum + 1 ≤ L := by clear * - hc2's2 hex_lt_L; omega
          have h4 : L ≤ ex + c2'.sum + v - 1 := by clear * - hc2's1 hex_lt_L hw3 hw_lt_vp hvp_v; omega
          exact max_le (le_min hDlo_le_Dhi (le_min (le_trans hL_b.1 hL2) (le_trans hL_b.1 h4)))
            (max_le (le_min (le_trans hL_b.2.1 hL1) (le_min (by clear * - hw3; omega) (le_trans hL_b.2.1 h4)))
              (le_min (le_trans h3 hL1) (le_min (le_trans h3 hL2) (by clear * - hw3 hw_lt_vp hvp_v; omega))))
        exact hsolve_bmin c1' c2' hk1 (by rw [hsc'', add_comm]) hc2'c hov_c2'
    · -- b2_min is TOO SMALL: minSum Lb2 k + w - 1 < max Dlo (ex + minSum Lc2 kc + 1)!
      -- Then k ≤ rb - 1 and (b2_max = [w^k], c2_min) overlaps with sB_max < ex + minSum Lc2 kc!
      have hgap_b : minSum Lb2 k + w - 1 < max Dlo (ex + minSum Lc2 kc + 1) := by
        by_contra hge
        have h1 : Dlo ≤ minSum Lb2 k + w - 1 := by clear * - hge; omega
        have h2 : ex + minSum Lc2 kc + 1 ≤ minSum Lb2 k + w - 1 := by clear * - hge; omega
        have h3 := le_trans (le_max_left _ _) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_right _ _)))
        have h4 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov_k (min_le_left _ _))
        have h5 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_right _ _)))
        have h6 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (min_le_left _ _))
        exact hbmin_ov (max_le (le_min hDlo_le_Dhi (le_min h1 h3))
          (max_le (le_min h4 (le_min (by clear * - hw3; omega) h5)) (le_min h6 (le_min h2 (by clear * - hmnc_le hw3 hw_lt_vp hvp_v; omega)))))
      have hmn_lt_mx : minSum Lb2 k < maxSum Lb2 k := by
        have hmx_ge : max Dlo (ex + minSum Lc2 kc + 1) ≤ maxSum Lb2 k + w - 1 :=
          max_le (le_trans (le_max_left _ _) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _))))
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _))))
        clear * - hgap_b hmx_ge hw3; omega
      have hk_le_rb1 : k ≤ rb - 1 := by
        by_contra hgt
        have hkeq : k = Lb2.length := by clear * - hgt hk_le hLb2_len; omega
        rw [hkeq, show minSum Lb2 Lb2.length = Lb2.sum by simp [minSum],
          show maxSum Lb2 Lb2.length = Lb2.sum by simp [maxSum]] at hmn_lt_mx
        clear * - hmn_lt_mx; omega
      set b2 : Multiset ℕ := Multiset.replicate k w
      set b1 : Multiset ℕ := a0 ::ₘ Multiset.replicate (rb - 1 - k) w
      have hspb' : (Lb2 : Multiset ℕ) = b1 + b2 := by
        change a0 ::ₘ (List.replicate (rb - 1) w : Multiset ℕ) = (a0 ::ₘ Multiset.replicate (rb - 1 - k) w) + Multiset.replicate k w
        rw [Multiset.coe_replicate, Multiset.cons_add, ← Multiset.replicate_add]
        congr 2; clear * - hk_le_rb1; omega
      have hb2c : b2.card = k := Multiset.card_replicate k w
      have hb2s : b2.sum = maxSum Lb2 k := by
        have hdrop : Lb2.drop (Lb2.length - k) = List.replicate k w := by
          have h1 : Lb2.length - k = (rb - 1 - k) + 1 := by clear * - hLb2_len hk_le_rb1 hrb1; omega
          rw [h1]; simp [Lb2, List.drop_replicate]; clear * - hk_le_rb1; omega
        simp [b2, maxSum, hdrop, Multiset.sum_replicate, List.sum_replicate, smul_eq_mul]
      have hmnb_eq : minSum Lb2 k = a0 + (k - 1) * w := by
        have htake : Lb2.take k = a0 :: List.replicate (k - 1) w := by
          cases k with | zero => omega | succ k' => simp [Lb2, List.take_replicate]; clear * - hk_le_rb1; omega
        simp [minSum, htake, List.sum_replicate, smul_eq_mul]
      have hmxb_eq : maxSum Lb2 k = k * w := by rw [← hb2s]; simp [b2, Multiset.sum_replicate, smul_eq_mul]
      have hdiff_b : maxSum Lb2 k ≤ minSum Lb2 k + w - 2 := by
        have hmul : k * w = (k - 1) * w + w := by
          calc k * w = ((k - 1) + 1) * w := by congr 1; clear * - hk1; omega
            _ = (k - 1) * w + w := by ring
        clear * - hmnb_eq hmxb_eq hmul hM_le_a0 hM2 hw3; omega
      -- Check Dlo ≤ ex + minSum Lc2 kc + v - 1!
      have hDlo_le_cmin : Dlo ≤ ex + minSum Lc2 kc + v - 1 := by
        have h1 : Dlo = p - 1 ∨ Dlo = ex + 1 := by dsimp only [Dlo]; exact max_choice _ _
        rcases h1 with hDp | hDex
        · have h2k : 2 * k ≤ minSum Lb2 k := minSum_ge_two_mul (fun x hx => (hLb2_b x hx).1) hk_le
          have h2kc : 2 * kc ≤ minSum Lc2 kc := minSum_ge_two_mul (fun z hz => (hLc2_b z hz).1) hkc_le
          by_contra hlt
          have hlt2 : minSum Lb2 k + w - 1 < p - 1 := by clear * - hDp hgap_b hlt hw3 hw_lt_vp hvp_v; omega
          dsimp only [ex] at hlt
          clear * - hDp hlt hlt2 h2k h2kc hkkc hwv9 hw3 hw_lt_vp hvp_v; omega
        · clear * - hDex hw3 hw_lt_vp hvp_v; omega
      rcases h2_minSum_split Lc2 hkc_le with ⟨c1, c2, hsc', hc2c, hc2s⟩
      have hov_max : max Dlo (max (b2.sum + 1) (ex + c2.sum + 1)) ≤
          min Dhi (min (b2.sum + w - 1) (ex + c2.sum + v - 1)) := by
        have hmx_ge : max Dlo (ex + minSum Lc2 kc + 1) ≤ maxSum Lb2 k + w - 1 :=
          max_le (le_trans (le_max_left _ _) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _))))
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (le_trans (min_le_right _ _) (min_le_left _ _))))
        have hc_hi : ex + minSum Lc2 kc + 1 ≤ Dhi :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_k (min_le_left _ _))
        have hb_hi : maxSum Lb2 k + 1 ≤ Dhi := by
          have h1 : Dlo ≤ Dhi := hDlo_le_Dhi
          clear * - hgap_b hdiff_b hc_hi h1 hw3; omega
        have hb_c : maxSum Lb2 k + 1 ≤ ex + minSum Lc2 kc + v - 1 := by
          clear * - hgap_b hdiff_b hDlo_le_cmin hw3 hw_lt_vp hvp_v; omega
        rw [hb2s, hc2s]
        exact max_le (le_min hDlo_le_Dhi (le_min (le_trans (le_max_left _ _) hmx_ge) hDlo_le_cmin))
          (max_le (le_min hb_hi (le_min (by clear * - hw3; omega) hb_c))
            (le_min hc_hi (le_min (le_trans (le_max_right _ _) hmx_ge) (by clear * - hw3 hw_lt_vp hvp_v; omega))))
      refine hfin b1 b2 c1 c2 hspb' hsc' (by clear * - hb2c hc2c hkkc; omega) hov_max (fun hne => Or.inr ?_)
      set g := (b2 + (ex ::ₘ c2)).gcd
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _)))) (by clear * - hw3 hw_lt_vp; omega)
      have hw_in_b2 : w ∈ b2 := Multiset.mem_replicate.mpr ⟨by clear * - hk1; omega, rfl⟩
      have hg_w : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hw_in_b2))
      have hg_ex : g ∣ ex := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self ex _)))
      have hg_b2 : g ∣ b2.sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hu)))
      have hg_c2s : g ∣ (ex + c2.sum) := by
        have h1 : g ∣ (ex ::ₘ c2).sum := Multiset.dvd_sum (fun u hu => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hu)))
        simpa [Multiset.sum_cons] using h1
      by_cases hlt_sc : b2.sum < ex + c2.sum
      · have hdiff_le : (ex + c2.sum) - b2.sum ≤ w - 2 := by
          have h1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hov_max (le_trans (min_le_right _ _) (min_le_left _ _)))
          clear * - h1 hlt_sc hw3; omega
        have hg_lt_w : g < w := by
          have hg_dvd_diff : g ∣ (ex + c2.sum) - b2.sum := Nat.dvd_sub hg_c2s hg_b2
          have h1 := Nat.le_of_dvd (by clear * - hlt_sc; omega) hg_dvd_diff; clear * - h1 hdiff_le hw3; omega
        have h2g_w : 2 * g ≤ w := by
          rcases hg_w with ⟨qw, hqw⟩
          have hqw2 : 2 ≤ qw := by
            by_contra hlt
            have hqw0 : qw ≠ 0 := by intro h; rw [h, mul_zero] at hqw; clear * - hqw hw3; omega
            have hqw1 : qw = 1 := by clear * - hlt hqw0; omega
            rw [hqw1, mul_one] at hqw; clear * - hqw hg_lt_w; omega
          have h1 : 2 * g ≤ qw * g := Nat.mul_le_mul_right g hqw2
          rw [mul_comm] at hqw; clear * - h1 hqw; omega
        have hc2_le : c2 ≤ (Lc2 : Multiset ℕ) := by rw [hsc']; exact Multiset.le_add_left _ _
        have hsum_c_ge : (2 * g) * c2.card ≤ g + c2.sum := by
          rcases hLc2_count_lt c2 hc2_le with hall | ⟨hb0_in_c2, her_v2⟩
          · have hge := h2_ms_ge_sum (m := c2) (k := 2 * g) (fun z hz => by
              have hzv := hall z hz
              have hz2 := (hLc2_b z (Multiset.mem_coe.mp (hsc' ▸ Multiset.mem_add.mpr (Or.inr hz)))).1
              have hgz : g ∣ z := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
              rcases hgz with ⟨qz, hqz⟩
              have hqz2 : 2 ≤ qz := by
                by_contra hlt
                have hqz1 : qz = 1 := by nlinarith only [hqz, hz2, hlt]
                have hzg : z = g := by nlinarith only [hqz, hqz1]
                clear * - hzg hz2 hzv h2g_w hw_lt_vp hvp_v; omega
              nlinarith only [hqz, hqz2])
            clear * - hge; omega
          · have hc2_eq := (Multiset.cons_erase hb0_in_c2).symm
            have h1 := congrArg Multiset.card hc2_eq
            have h2 := congrArg Multiset.sum hc2_eq
            simp only [Multiset.card_cons, Multiset.sum_cons] at h1 h2
            have hge_er := h2_ms_ge_sum (m := c2.erase b0) (k := 2 * g) (fun z hz => by
              have hzv := her_v2 z hz
              have hzm : z ∈ c2 := hc2_eq ▸ Multiset.mem_cons_of_mem hz
              have hz2 := (hLc2_b z (Multiset.mem_coe.mp (hsc' ▸ Multiset.mem_add.mpr (Or.inr hzm)))).1
              have hgz : g ∣ z := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hzm)))
              rcases hgz with ⟨qz, hqz⟩
              have hqz2 : 2 ≤ qz := by
                by_contra hlt
                have hqz1 : qz = 1 := by nlinarith only [hqz, hz2, hlt]
                have hzg : z = g := by nlinarith only [hqz, hqz1]
                clear * - hzg hz2 hzv h2g_w hw_lt_vp hvp_v; omega
              nlinarith only [hqz, hqz2])
            have hgb0 : g ≤ b0 := Nat.le_of_dvd (by clear * - hM_le_b0 hM2; omega)
              (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hb0_in_c2))))
            have hmul : (2 * g) * c2.card = 2 * g + (2 * g) * (c2.erase b0).card := by
              rw [h1]; ring
            clear * - hmul hge_er hgb0 h2; omega
        have hg_ex_le : g ≤ ex := Nat.le_of_dvd (by clear * - hw3 hw_lt_vp; omega) hg_ex
        have hsum_b_ge : (2 * g) * b2.card ≤ b2.sum := by
          rw [hb2c, hb2s, hmxb_eq]; rw [mul_comm]; exact Nat.mul_le_mul_left k h2g_w
        have h2s : 2 * g * (b2.card + c2.card) ≤ b2.sum + (ex + c2.sum) := by
          rw [Nat.mul_add]; clear * - hsum_b_ge hsum_c_ge hg_ex_le; omega
        rcases hg_b2 with ⟨A, hA⟩; rcases hg_c2s with ⟨B, hB⟩
        have hne_AB : A ≠ B := by intro h; subst h; clear * - hA hB hne; omega
        have h2le : 2 * (b2.card + c2.card) ≤ A + B := by
          apply Nat.le_of_mul_le_mul_left _ hg_pos
          have h1 : g * (2 * (b2.card + c2.card)) = 2 * g * (b2.card + c2.card) := by ring
          have h2 : g * (A + B) = g * A + g * B := by ring
          rw [h1, h2, ← hA, ← hB]; exact h2s
        rw [Multiset.sum_cons, hA, hB]
        rcases le_total A B with h | h
        · exact le_trans (Nat.mul_le_mul_left g (by simp only [Multiset.card_cons]; clear * - h h2le hne_AB; omega)) (le_max_right _ _)
        · exact le_trans (Nat.mul_le_mul_left g (by simp only [Multiset.card_cons]; clear * - h h2le hne_AB; omega)) (le_max_left _ _)
      · -- b2.sum > ex + c2.sum (only possible when Dlo > ex + minSum Lc2 kc + 1, so Dlo = p - 1!)
        exfalso
        have hDlo_gt : ex + minSum Lc2 kc + 1 < Dlo := by clear * - hlt_sc hb2s hc2s hgap_b hdiff_b hw3; omega
        have hDp : Dlo = p - 1 := by
          have h1 : Dlo = p - 1 ∨ Dlo = ex + 1 := by dsimp only [Dlo]; exact max_choice _ _
          rcases h1 with h | h; exact h; clear * - h hDlo_gt; omega
        have h2k : 2 * k ≤ minSum Lb2 k := minSum_ge_two_mul (fun x hx => (hLb2_b x hx).1) hk_le
        have h2kc : 2 * kc ≤ minSum Lc2 kc := minSum_ge_two_mul (fun z hz => (hLc2_b z hz).1) hkc_le
        have hlt1 : minSum Lb2 k + w - 1 < p - 1 := by clear * - hDp hgap_b hDlo_gt; omega
        have hlt2 : ex + minSum Lc2 kc + 1 < p - 1 := by clear * - hDp hDlo_gt; omega
        dsimp only [ex] at hlt2
        clear * - hlt1 hlt2 h2k h2kc hkkc hw3 hw_lt_vp; omega

/-- Complete `B_ALLW` solver (`Lb = [w^{rb}]`, `rb ≥ 1`, `wp = w < vp ≤ v`):
    tries `h2_const_find_k` + `h2_const_overlap_my` + `h2_c2_fixed_eq_solve` at `f2 = p`;
    on crossing gap: if `bf = {M, y}, cf = 0`, solves directly at complementary `(b1k, c1k + 1)` at `f2 = q`;
    if `bf.card = 1, cf.card = 1` (requiring `9 ≤ w + v`), derives `∀ z ∈ Lc, v - 2 ≤ z` and calls `h2_c2_allw_opwb_finish`! -/
private lemma h2_c2_allw_side {d p q s M y vp w v : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLb_allw : ∀ x ∈ Lb, x = w)
    (hb_b : ∀ x ∈ Lb, M ≤ x ∧ x ≤ w) (hc_b : ∀ z ∈ Lc, M ≤ z ∧ z ≤ vp)
    (hw3 : 3 ≤ w) (hw_lt_vp : w < vp) (hvp_v : vp ≤ v) (hw_s : w - 3 ≤ s)
    (hM2 : 2 ≤ M) (hMy : M < y) (hndvd : ¬ M ∣ y)
    (hM_in : M ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M ≤ x) (hcf_M : ∀ z ∈ cf, M ≤ z)
    (hbf_w : ∀ x ∈ bf, x ≤ w) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : w ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb_c3 : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc_c3 : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc : ∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u < t)
    (hc_nc : ∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u < t)
    (hsp2 : (∃ u ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ t ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), u + 2 ≤ t) ∨
      (∃ u ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ t ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), u + 2 ≤ t))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hcases :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ w) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ w))
    (hwv9_if : cf ≠ 0 → 9 ≤ w + v)
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos)) :
    ∃ X Y Z : Perm (Fin d),
      fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      X * Y * Z = 1 ∧ Transitive X Y Z := by
  set rb := Lb.length
  have hrb1 : 1 ≤ rb := List.length_pos_of_ne_nil hLb_ne
  have hLb_ms : (Lb : Multiset ℕ) = Multiset.replicate rb w :=
    Multiset.eq_replicate.mpr ⟨by simp [rb], fun x hx => hLb_allw x (Multiset.mem_coe.mp hx)⟩
  have hLb_sum : Lb.sum = rb * w := by
    have := congrArg Multiset.sum hLb_ms; simpa [Multiset.sum_replicate, smul_eq_mul] using this
  have hmn_b : ∀ k, k ≤ rb → minSum Lb k = k * w := fun k hk => by
    have h1 : (Lb.take k : Multiset ℕ) = Multiset.replicate k w :=
      Multiset.eq_replicate.mpr ⟨by simp [List.length_take]; omega, fun x hx => hLb_allw x (List.mem_of_mem_take (Multiset.mem_coe.mp hx))⟩
    have := congrArg Multiset.sum h1; simpa [minSum, Multiset.sum_replicate, smul_eq_mul] using this
  have hmx_b : ∀ k, k ≤ rb → maxSum Lb k = k * w := fun k hk => by
    have h1 : (Lb.drop (Lb.length - k) : Multiset ℕ) = Multiset.replicate k w :=
      Multiset.eq_replicate.mpr ⟨by simp [List.length_drop]; omega, fun x hx => hLb_allw x (List.mem_of_mem_drop (Multiset.mem_coe.mp hx))⟩
    have := congrArg Multiset.sum h1; simpa [maxSum, Multiset.sum_replicate, smul_eq_mul] using this
  have hM_le_w : M ≤ w := (hb_b w (by rcases List.exists_mem_of_ne_nil _ hLb_ne with ⟨u, hu⟩; rwa [hLb_allw u hu] at hu)).1
  have hLc_ge2 : ∀ z ∈ Lc, 2 ≤ z := fun z hz => le_trans hM2 (hc_b z hz).1
  have hsolve_ov : ∀ (f1 f2 k kc : ℕ), 4 ≤ f1 → 4 ≤ f2 → f1 + f2 + s = d →
      k ≤ rb → kc ≤ Lc.length → k + kc = f2 - 3 →
      max (max f2 (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + k * w + 1) (cf.sum + minSum Lc kc + 1)) ≤
        min (f2 + s) (min (bf.sum + k * w + w - 1) (cf.sum + maxSum Lc kc + v - 1)) →
      ∃ X Y Z : Perm (Fin d),
        fullCycleType X = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        X * Y * Z = 1 ∧ Transitive X Y Z := by
    intro f1 f2 k kc hf1 hf2 hpqs' hk_le hkc_le hkkc hov
    rcases h2_const_overlap_my hf1 hf2 hs1 hpqs' hsc hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_cf_card
        hM_le_w le_rfl (fun z hz => (hc_b z hz).1) (fun z hz => le_trans (hc_b z hz).2 hvp_v)
        hw3 (by clear * - hw3 hw_lt_vp hvp_v; omega) (by clear * - hw3 hw_lt_vp hvp_v; omega)
        (by rw [← hLb_sum]; exact hb_sum) hc_sum (by clear * - hcard hpqs hpqs' hf1 hf2 hq4 hqp; omega) hk_le hkc_le hkkc hov with
      hsol | heq
    · rw [hLb_ms]; exact hsol
    · exact h2_c2_fixed_eq_solve hf1 hf2 hs1 hpqs' hsb hsc hb_b hc_b hw3 le_rfl hvp_v hw_lt_vp hw_s
        hM2 hMy hndvd hbf_M hcf_M hbf_w hcf_vp hbf_cf_card hwp_in_b hvp_in_c hb_c3 hc_c3 hb_nc hc_nc hsp2
        hb_sum hc_sum (by clear * - hcard hpqs hpqs' hf1 hf2 hq4 hqp; omega)
        (by rcases hcases with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
        hk_le hkc_le hkkc
        (by rw [hmn_b k hk_le, hmx_b k hk_le]) (by rw [hmn_b k hk_le]; exact heq)
  -- Run h2_const_find_k at f2 = p using h2_c2_my_hlo for ok_u(klo) and ok_l(khi)!
  have hcases_ext :
      (bf = {M, y} ∧ cf = 0 ∧ y ≤ w ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
      (bf = {M} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M} ∧ y ≤ w) ∨
      (bf = 0 ∧ cf = {M, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M ≤ x ∨ y ≤ x) ∧
        (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)) := by
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3, Or.inl hLb_ne⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  have hDlo_p := h2_c2_my_d2_lo_le hq4 hqp hs1 hpqs hb_b hc_b hw3 le_rfl hvp_v hw_lt_vp hM2 hMy hndvd
    hb_sum hc_sum hcard hcases_ext hLb0_vp
  have hhlo_p := (h2_c2_my_hlo hq4 hqp hs1 hpqs hsb hb_b hc_b hw3 le_rfl hvp_v hw_lt_vp hM2 hMy
    hb_sum hc_sum hcard hDlo_p hcases_ext hLb0_vp).1
  obtain ⟨Dp, hDp_def⟩ : ∃ x, x = max p (max (bf.sum + 1) (cf.sum + 1)) := ⟨_, rfl⟩
  rw [← hDp_def] at hDlo_p
  set klo := max 0 (p - 3 - Lc.length)
  set khi := min rb (p - 3)
  have hDp_b : p ≤ Dp ∧ bf.sum + 1 ≤ Dp ∧ cf.sum + 1 ≤ Dp := by
    rw [hDp_def]
    exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hDp_or_all : Dp = p ∨ Dp = bf.sum + 1 ∨ Dp = cf.sum + 1 := by
    rw [hDp_def]
    rcases max_choice p (max (bf.sum + 1) (cf.sum + 1)) with h | h
    · exact Or.inl h
    · rcases max_choice (bf.sum + 1) (cf.sum + 1) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have hok_u_p : max Dp (bf.sum + klo * w + 1) ≤ min (p + s) (cf.sum + maxSum Lc (p - 3 - klo) + v - 1) := by
    have hhi_c : Dp - cf.sum ≤ Lc.sum + (v - 1) := by clear * - hDlo_p hc_sum hpqs hq4 hw3 hw_lt_vp hvp_v; omega
    have hgc_c := (gcMinK_spec (L := Lc) (w := v) (t := Dp - cf.sum) hhi_c).2
    have hmono_c := maxSum_mono Lc (show gcMinK Lc v (Dp - cf.sum) ≤ p - 3 - klo by
      have h1 := (gcMinK_spec (L := Lc) (w := v) (t := Dp - cf.sum) hhi_c).1
      rw [hDp_def] at h1 ⊢; clear * - hhlo_p h1 klo; omega)
    have hDp_c : Dp ≤ cf.sum + maxSum Lc (p - 3 - klo) + v - 1 := by clear * - hgc_c hmono_c hDp_b hw3 hw_lt_vp hvp_v; omega
    by_cases hk0 : klo = 0
    · rw [hk0] at hDp_c
      rw [hk0, zero_mul, add_zero]
      exact max_le (le_min hDlo_p hDp_c) (le_min (le_trans hDp_b.2.1 hDlo_p) (le_trans hDp_b.2.1 hDp_c))
    · have hk_eq : klo = p - 3 - Lc.length := by clear * - hk0; omega
      have hkc_eq : p - 3 - klo = Lc.length := by dsimp only [klo] at hk0 hk_eq; clear * - hk0 hk_eq; omega
      have hrem : rb - klo = q - 3 := by dsimp only [klo] at hk0 hk_eq; clear * - hk0 hk_eq hcard hq4 hqp rb; omega
      have hmul : klo * w + (q - 3) * w = rb * w := by rw [← Nat.add_mul]; congr 1; clear * - hrem hk_eq hcard hq4 hqp rb; omega
      have h3q : 3 * (q - 3) ≤ (q - 3) * w := by rw [mul_comm]; exact Nat.mul_le_mul_left (q - 3) hw3
      rw [hkc_eq, show maxSum Lc Lc.length = Lc.sum by simp [maxSum]] at hDp_c ⊢
      exact max_le (le_min hDlo_p hDp_c)
        (le_min (by clear * - hmul h3q hLb_sum hb_sum hpqs hq4 hw3; omega)
          (by clear * - hmul h3q hLb_sum hb_sum hc_sum hq4 hw3 hw_lt_vp hvp_v; omega))
  have hok_l_p : max Dp (cf.sum + minSum Lc (p - 3 - khi) + 1) ≤ min (p + s) (bf.sum + khi * w + w - 1) := by
    have hhi_b : Dp - bf.sum ≤ Lb.sum + (w - 1) := by clear * - hDlo_p hb_sum hpqs hq4 hw3; omega
    have hgc_b := (gcMinK_spec (L := Lb) (w := w) (t := Dp - bf.sum) hhi_b).2
    have hmono_b := maxSum_mono Lb (show gcMinK Lb w (Dp - bf.sum) ≤ khi by
      have h1 := (gcMinK_spec (L := Lb) (w := w) (t := Dp - bf.sum) hhi_b).1
      rw [hDp_def] at h1 ⊢; clear * - hhlo_p h1 khi rb; omega)
    rw [hmx_b khi (min_le_left _ _)] at hmono_b
    have hDp_b' : Dp ≤ bf.sum + khi * w + w - 1 := by clear * - hgc_b hmono_b hDp_b hw3; omega
    by_cases hk_eq : khi = p - 3
    · rw [hk_eq, Nat.sub_self]; simp only [minSum, List.take_zero, List.sum_nil, add_zero]
      rw [← hk_eq]
      exact max_le (le_min hDlo_p hDp_b') (le_min (le_trans hDp_b.2.2 hDlo_p) (le_trans hDp_b.2.2 hDp_b'))
    · have hk_rb : khi = rb := by clear * - hk_eq; omega
      have hkc_le : p - 3 - khi ≤ Lc.length := by clear * - hk_rb hcard hq4 hqp; omega
      have hcmpl := minSum_add_maxSum_compl Lc hkc_le
      have hrem : Lc.length - (p - 3 - khi) = q - 3 := by clear * - hk_rb hcard hq4 hqp; omega
      have h2q : 2 * (q - 3) ≤ maxSum Lc (Lc.length - (p - 3 - khi)) := by
        have h1 := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - (p - 3 - khi)) (by clear * -; omega); clear * - h1 hrem; omega
      exact max_le (le_min hDlo_p hDp_b')
        (le_min (by clear * - hcmpl h2q hrem hc_sum hpqs hq4 hw3 hw_lt_vp hvp_v; omega)
          (by rw [hk_rb] at hcmpl ⊢; clear * - hcmpl h2q hrem hb_sum hLb_sum hc_sum hq4 hw3 hw_lt_vp hvp_v; omega))
  rcases h2_const_find_k hsc (by clear * - hw3; omega) (by clear * - hw3 hw_lt_vp hvp_v; omega)
      (by dsimp only [klo, khi, rb]; clear * - hcard hq4 hqp; omega : klo ≤ khi)
      (min_le_right _ _) (by dsimp only [klo]; clear * -; omega) hDlo_p hok_u_p hok_l_p with
    ⟨kp, hkpl, hkph, hPkp, hov_p | ⟨hkp_lt, hfail_u, hfail_l⟩⟩
  · exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl rfl
      (hsolve_ov q p kp (p - 3 - kp) hq4 (by clear * - hq4 hqp; omega) (by clear * - hpqs; omega) (le_trans hkph (min_le_left _ _))
        (by dsimp only [klo] at hkpl; clear * - hkpl; omega) (by have h1 := le_trans hkph (min_le_right _ _); clear * - h1; omega)
        (by rw [← hDp_def]; exact hov_p))
  · -- Crossing gap at f2 = p!
    set kcp := p - 3 - kp
    have hkp_le : kp + 1 ≤ rb := by have h1 := lt_of_lt_of_le hkp_lt (min_le_left _ _); clear * - h1; omega
    have hkcp1 : 1 ≤ kcp := by have h1 := lt_of_lt_of_le hkp_lt (min_le_right _ _); clear * - h1; omega
    have hkcp_le : kcp ≤ Lc.length := by dsimp only [klo] at hkpl; clear * - hkpl; omega
    have hLc_ne : Lc ≠ [] := by intro h; rw [h] at hkcp_le; simp at hkcp_le; clear * - hkcp_le hkcp1; omega
    have hsb_sc : bf.sum + cf.sum = M + y := by
      rcases hcases with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · simp
      · simp
      · simp; omega
    have h2mnc : 2 * kcp ≤ minSum Lc kcp := minSum_ge_two_mul hLc_ge2 hkcp_le
    have h2mxc : 2 * (kcp - 1) ≤ maxSum Lc (kcp - 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcp_le; omega)
    have hDlo_not_b : Dp ≤ bf.sum + (kp + 1) * w + 1 := by
      by_contra hlt
      have hDp_gt : cf.sum + maxSum Lc (p - 3 - (kp + 1)) + v - 1 < Dp := by clear * - hfail_u hlt hDlo_p; omega
      rcases hDp_or_all with h | h | h
      · have h2b : 2 * (kp + 1) ≤ (kp + 1) * w := by nlinarith only [hw3]
        have h1 : p - 3 - (kp + 1) = kcp - 1 := by clear * - hkcp1; omega
        rw [h1] at hDp_gt
        clear * - h hlt hDp_gt h2b h2mxc hsb_sc hM2 hMy hkcp1 hw3 hw_lt_vp hvp_v kcp; omega
      · clear * - h hlt; omega
      · clear * - h hDp_gt hw3 hw_lt_vp hvp_v; omega
    have hDlo_not_c : Dp ≤ cf.sum + minSum Lc kcp + 1 := by
      by_contra hlt
      have hDp_gt : bf.sum + kp * w + w - 1 < Dp := by clear * - hfail_l hlt hDlo_p; omega
      rcases hDp_or_all with h | h | h
      · have h2b : 2 * kp ≤ kp * w := by nlinarith only [hw3]
        clear * - h hlt hDp_gt h2b h2mnc hsb_sc hM2 hMy hkcp1 hw3 kcp; omega
      · clear * - h hDp_gt hw3; omega
      · clear * - h hlt; omega
    -- Dispatch bf = {M, y}, cf = 0 (solved directly at complementary pair at f2 = q!) vs bf.card = 1, cf.card = 1!
    rcases hcases with ⟨hbf_eq, hcf_eq, hy_w⟩ | h11
    · -- bf = {M, y}, cf = 0!
      have hsb_eq : bf.sum = M + y := by rw [hbf_eq]; simp
      have hsc_eq : cf.sum = 0 := by rw [hcf_eq]; simp
      set b1k := rb - (kp + 1)
      set c1k := Lc.length - kcp
      have hrem_sum : b1k + c1k = q - 4 := by clear * - hcard hkp_le hkcp_le hkcp1; omega
      have hvp_in_Lc : vp ∈ Lc := by
        rw [hcf_eq, zero_add] at hvp_in_c; exact Multiset.mem_coe.mp hvp_in_c
      have hcmpl_c1 : minSum Lc kcp + maxSum Lc c1k = Lc.sum := minSum_add_maxSum_compl Lc hkcp_le
      have hcmpl_c2 : minSum Lc (c1k + 1) + maxSum Lc (kcp - 1) = Lc.sum := by
        have h1 := minSum_add_maxSum_compl Lc (k := c1k + 1) (by clear * - hkcp1 hkcp_le c1k; omega)
        rwa [show Lc.length - (c1k + 1) = kcp - 1 by clear * - hkcp1 hkcp_le c1k; omega] at h1
      have hmul_b : (kp + 1) * w + b1k * w = rb * w := by rw [← Nat.add_mul]; congr 1; clear * - hkp_le b1k; omega
      have hmul_k1 : (kp + 1) * w = kp * w + w := by ring
      -- Split on whether p + s clips either side.
      by_cases hclip : p + s < bf.sum + (kp + 1) * w + 1 ∨ p + s < cf.sum + minSum Lc kcp + 1
      · -- Only possible at q = 4, b1k = 0, c1k = 0.
        have h3b1 : 3 * b1k ≤ b1k * w := by nlinarith only [hw3]
        have h2c1 : 2 * c1k ≤ maxSum Lc c1k := maxSum_ge_two_mul hLc_ge2 (by clear * - c1k; omega)
        have h2c1_p : 1 ≤ c1k → 2 * c1k + (vp - 2) ≤ maxSum Lc c1k := fun hc1 => by
          have hlast : vp = Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos) := by
            have h1 := (hc_b _ (List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos))).2
            rcases List.getElem_of_mem hvp_in_Lc with ⟨i, hi, rfl⟩
            have h2 := list_getElem_mono_of_pairwise hsc (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
            clear * - h1 h2; omega
          have hlen_d : (Lc.drop (Lc.length - c1k)).length = c1k := by simp only [List.length_drop]; clear * - hkcp_le c1k; omega
          have hne_d : Lc.drop (Lc.length - c1k) ≠ [] := by intro h; rw [h] at hlen_d; simp at hlen_d; clear * - hlen_d hc1; omega
          have hdl := (List.dropLast_append_getLast hne_d).symm
          have hgl : (Lc.drop (Lc.length - c1k)).getLast hne_d = vp := by
            rw [List.getLast_eq_getElem, List.getElem_drop]
            have hidx : Lc.length - c1k + ((Lc.drop (Lc.length - c1k)).length - 1) = Lc.length - 1 := by
              rw [hlen_d]; clear * - hc1 hkcp_le c1k; omega
            simp only [hidx]; exact hlast.symm
          rw [hgl] at hdl
          have hsum_d := congrArg List.sum hdl; simp only [List.sum_append, List.sum_singleton] at hsum_d
          have h2dl := list_length_mul_le_sum (L := (Lc.drop (Lc.length - c1k)).dropLast) (a := 2)
            (fun z hz => hLc_ge2 z (List.mem_of_mem_drop (List.mem_of_mem_dropLast hz)))
          have hlen_dl : (Lc.drop (Lc.length - c1k)).dropLast.length = c1k - 1 := by
            rw [List.length_dropLast, hlen_d]
          dsimp only [maxSum]; clear * - hsum_d h2dl hlen_dl hc1 hw3 hw_lt_vp; omega
        have hhd_lt : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) + 1 ≤ v := by
          rcases hc_nc with ⟨u, hu, t, ht, hut⟩
          have htv : t ≤ v := by
            rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
            rw [hcf_eq, zero_add] at ht'; exact le_trans (hc_b t (Multiset.mem_coe.mp ht')).2 hvp_v
          rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hut htv; omega)
          rw [hcf_eq, zero_add] at hu'
          rcases List.getElem_of_mem (Multiset.mem_coe.mp hu') with ⟨i, hi, rfl⟩
          have hle := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
          clear * - hle hut htv; omega
        -- b1k = 0 ∧ c1k = 0 ∧ q = 4 is the only way p + s clips!
        have hb1_0 : b1k = 0 ∧ c1k = 0 ∧ q = 4 := by
          have h2 : b1k * w + w ≤ q ∧ maxSum Lc c1k + v ≤ q + 1 := by
            rcases hclip with ha | hb
            · refine ⟨by clear * - ha hmul_b hLb_sum hb_sum hpqs; omega, ?_⟩
              by_cases h1' : p + s < cf.sum + minSum Lc kcp + 1
              · clear * - h1' hcmpl_c1 hc_sum hpqs; omega
              · have hl' : bf.sum + kp * w + w - 1 < cf.sum + minSum Lc kcp + 1 := by clear * - hfail_l hDlo_not_c h1'; omega
                clear * - ha hl' hmul_k1 hmul_b hLb_sum hb_sum hcmpl_c1 hc_sum hpqs; omega
            · refine ⟨?_, by clear * - hb hcmpl_c1 hc_sum hpqs; omega⟩
              by_cases h1' : p + s < bf.sum + (kp + 1) * w + 1
              · clear * - h1' hmul_b hLb_sum hb_sum hpqs; omega
              · have hu' : cf.sum + maxSum Lc (p - 3 - (kp + 1)) + v - 1 < bf.sum + (kp + 1) * w + 1 := by
                  clear * - hfail_u hDlo_not_b h1'; omega
                have hgc_c := h2_minSum_le_maxSum_pred_add_head hsc hkcp1 hkcp_le
                rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp1 kcp; omega] at hu'
                clear * - hb hu' hgc_c hhd_lt hmul_b hLb_sum hb_sum hcmpl_c1 hc_sum hpqs; omega
          by_cases hc1_pos : 1 ≤ c1k
          · have h2p := h2c1_p hc1_pos
            clear * - h2 h2p h3b1 hrem_sum hq4 hw3 hw_lt_vp hvp_v; omega
          · clear * - h2 h2c1 h3b1 hrem_sum hc1_pos hq4 hw3 hw_lt_vp hvp_v; omega
        rcases hb1_0 with ⟨hb10, hc10, hq_eq4⟩
        -- Solve directly at f2 = q = 4, k = 0, kc = 1!
        have hmx_c1 : vp ≤ maxSum Lc 1 := by
          have hlast : vp = Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos) := by
            have h1 := (hc_b _ (List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos))).2
            rcases List.getElem_of_mem hvp_in_Lc with ⟨i, hi, rfl⟩
            have h2 := list_getElem_mono_of_pairwise hsc (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
            clear * - h1 h2; omega
          have h1 : Lc.drop (Lc.length - 1) = [vp] := by
            have hLc_pos := List.length_pos_of_ne_nil hLc_ne
            have hlen1 : (Lc.drop (Lc.length - 1)).length = 1 := by simp only [List.length_drop]; clear * - hLc_pos; omega
            rcases List.length_eq_one_iff.mp hlen1 with ⟨u, hu⟩
            have hgl : u = vp := by
              have h0 : (Lc.drop (Lc.length - 1))[0]'(by rw [hlen1]; decide) =
                  Lc[Lc.length - 1]'(Nat.sub_lt hLc_pos one_pos) := by
                rw [List.getElem_drop]; simp only [Nat.add_zero]
              simp only [hu, List.getElem_cons_zero] at h0
              rw [← hlast] at h0; exact h0
            rw [hu, hgl]
          simp [maxSum, h1]
        have hmn_c1_le : minSum Lc 1 ≤ vp := by
          have htake : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
            cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
          have h1 := (hc_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))).2
          simp [minSum, htake]; exact h1
        have hsb_le_qs : bf.sum + 1 ≤ q + s := by
          have hLc_s_ge : 2 * Lc.length + (vp - 2) ≤ Lc.sum := by
            have h1 := (Multiset.cons_erase (Multiset.mem_coe.mpr hvp_in_Lc)).symm
            have h2 := congrArg Multiset.card h1; have h3 := congrArg Multiset.sum h1
            simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.card_cons, Multiset.sum_cons] at h2 h3
            have h4 := h2_ms_ge_sum (m := (Lc : Multiset ℕ).erase vp) (k := 2) (fun z hz =>
              hLc_ge2 z (Multiset.mem_coe.mp (h1 ▸ Multiset.mem_cons_of_mem hz)))
            clear * - h2 h3 h4 hw3 hw_lt_vp; omega
          have hrb_w : (w - 2) * rb + 2 * rb = rb * w := by
            calc (w - 2) * rb + 2 * rb = ((w - 2) + 2) * rb := by ring
              _ = rb * w := by rw [Nat.sub_add_cancel (by clear * - hw3; omega), mul_comm]
          have hrb_w2 : w - 2 ≤ (w - 2) * rb := by
            calc w - 2 = (w - 2) * 1 := (mul_one _).symm
              _ ≤ (w - 2) * rb := Nat.mul_le_mul_left _ hrb1
          clear * - hLc_s_ge hrb_w hrb_w2 hLb_sum hb_sum hc_sum hpqs hcard hq_eq4 hsb_eq hM2 hMy hy_w hw3 hw_lt_vp hvp_v hrb1; omega
        have hov_q4 : max (max q (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + 0 * w + 1) (cf.sum + minSum Lc 1 + 1)) ≤
            min (q + s) (min (bf.sum + 0 * w + w - 1) (cf.sum + maxSum Lc 1 + v - 1)) := by
          simp only [zero_mul, add_zero, hsc_eq]
          have hmx0 : maxSum Lc c1k = 0 := by rw [hc10]; simp [maxSum]
          have hv_le5 : v ≤ 5 := by
            rcases hclip with ha | hb
            · by_cases h1' : p + s < cf.sum + minSum Lc kcp + 1
              · clear * - h1' hcmpl_c1 hmx0 hc_sum hpqs hq_eq4; omega
              · have hl' : bf.sum + kp * w + w - 1 < cf.sum + minSum Lc kcp + 1 := by clear * - hfail_l hDlo_not_c h1'; omega
                clear * - ha hl' hmul_k1 hmul_b hLb_sum hb_sum hcmpl_c1 hmx0 hc_sum hpqs hb10 hq_eq4; omega
            · clear * - hb hcmpl_c1 hmx0 hc_sum hpqs hq_eq4; omega
          have hmn_le_qs : minSum Lc 1 + 1 ≤ q + s := by
            clear * - hmn_c1_le hv_le5 hvp_v hsb_eq hM2 hMy hsb_le_qs hw3; omega
          clear * - hsb_le_qs hmn_le_qs hmx_c1 hmn_c1_le hv_le5 hvp_v hsb_eq hM2 hMy hy_w hw3 hw_lt_vp hq_eq4 hs1; omega
        exact hsolve_ov p q 0 1 (by clear * - hq4 hqp; omega) hq4 hpqs (Nat.zero_le _) (List.length_pos_of_ne_nil hLc_ne) (by clear * - hq_eq4; omega) hov_q4
      · -- No p + s clipping at f2 = p! Complementary pair (k_q = b1k, kc_q = c1k + 1) at f2 = q ALWAYS overlaps!
        push Not at hclip
        have hu_strict : cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * w + 1 := by
          rw [show kcp - 1 = p - 3 - (kp + 1) by clear * - hkcp1 kcp; omega]; clear * - hfail_u hDlo_not_b hclip; omega
        have hl_strict : bf.sum + kp * w + w - 1 < cf.sum + minSum Lc kcp + 1 := by
          clear * - hfail_l hDlo_not_c hclip; omega
        have hcomp1 : maxSum Lc c1k + v - 1 ≤ b1k * w + w := by
          clear * - hl_strict hmul_k1 hmul_b hLb_sum hb_sum hcmpl_c1 hc_sum hsc_eq; omega
        have hcomp2 : b1k * w + w ≤ minSum Lc (c1k + 1) + 1 := by
          clear * - hu_strict hmul_b hLb_sum hb_sum hcmpl_c2 hc_sum hsc_eq; omega
        have hmn_c_q : minSum Lc (c1k + 1) ≤ maxSum Lc c1k + v := by
          have h1 := h2_minSum_le_maxSum_pred_add_head hsc (kc := c1k + 1) (by clear * -; omega) (by clear * - hkcp1 hkcp_le c1k; omega)
          have h2 : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) ≤ v := le_trans (hc_b _ (List.getElem_mem _)).2 hvp_v
          rw [Nat.add_sub_cancel] at h1; clear * - h1 h2; omega
        have hmn_le_mx_q : minSum Lc (c1k + 1) ≤ maxSum Lc (c1k + 1) := minSum_le_maxSum hsc (by clear * - hkcp1 hkcp_le c1k; omega)
        -- 1) bf.sum + b1k * w + 1 ≤ maxSum Lc (c1k + 1) + v - 1!
        have hb_le_c_q : bf.sum + b1k * w + 1 ≤ maxSum Lc (c1k + 1) + v - 1 := by
          by_cases hM_y_ok : M + y + 3 ≤ w + v
          · clear * - hcomp2 hmn_le_mx_q hsb_eq hM_y_ok hw3 hw_lt_vp hvp_v; omega
          · -- Only corner: v = w + 1, M = w - 1, y = w (so vp = v = w + 1, Lc[0] = w - 1, minSum < maxSum)!
            have hv_eq : v = w + 1 := by clear * - hM_y_ok hMy hy_w hw_lt_vp hvp_v; omega
            have hM_eq : M = w - 1 := by clear * - hM_y_ok hMy hy_w hw_lt_vp hvp_v; omega
            have hy_eq : y = w := by clear * - hM_y_ok hMy hy_w hw_lt_vp hvp_v; omega
            have hvp_eq : vp = w + 1 := by clear * - hv_eq hw_lt_vp hvp_v; omega
            have hLc0_eq : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = w - 1 := by
              have hge := (hc_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))).1
              have hlt_c : ∃ z ∈ Lc, z + 2 ≤ v := by
                rcases hsp2 with ⟨u, hu, t, ht, hut⟩ | ⟨u, hu, t, ht, hut⟩
                · exfalso
                  have huM : M ≤ u := by
                    rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hM_eq; omega)
                    rcases Multiset.mem_add.mp hu' with h1 | h2; exact hbf_M u h1; exact (hb_b u (Multiset.mem_coe.mp h2)).1
                  have htw : t ≤ w := by
                    rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
                    rcases Multiset.mem_add.mp ht' with h1 | h2; exact hbf_w t h1; exact (hb_b t (Multiset.mem_coe.mp h2)).2
                  clear * - huM htw hut hM_eq; omega
                · have htv : t ≤ v := by
                    rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
                    rw [hcf_eq, zero_add] at ht'; exact le_trans (hc_b t (Multiset.mem_coe.mp ht')).2 hvp_v
                  rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hut htv; omega)
                  rw [hcf_eq, zero_add] at hu'; exact ⟨u, Multiset.mem_coe.mp hu', by clear * - hut htv; omega⟩
              rcases hlt_c with ⟨z, hz, hz2⟩
              rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
              have hle := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi; clear * - hge hle hz2 hv_eq hM_eq; omega
            have hstrict_k : c1k + 1 < Lc.length := by
              by_contra hge
              have hkcp_1 : kcp = 1 := by clear * - hge hkcp1 hkcp_le c1k; omega
              have hmn1 : minSum Lc 1 = w - 1 := by
                have htake : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
                  cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
                simp [minSum, htake, hLc0_eq]
              rw [hkcp_1, hmn1] at hl_strict
              clear * - hl_strict hsb_eq hM_eq hy_eq hsc_eq hw3; omega
            have hlast_eq : Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos) = w + 1 := by
              have h1 := (hc_b _ (List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos))).2
              rcases List.getElem_of_mem hvp_in_Lc with ⟨i, hi, rfl⟩
              have h2 := list_getElem_mono_of_pairwise hsc (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
              clear * - h1 h2 hvp_eq; omega
            have hmn_lt_mx : minSum Lc (c1k + 1) < maxSum Lc (c1k + 1) :=
              h2_minSum_lt_maxSum_of_nonconst hsc (by clear * -; omega) hstrict_k (by clear * - hLc0_eq hlast_eq hw3; omega)
            clear * - hcomp2 hmn_lt_mx hsb_eq hv_eq hM_eq hy_eq hw3; omega
        -- 2) bf.sum + b1k * w + 1 ≤ q + s (i.e., p + 1 ≤ (kp + 2) * w)!
        have hb_le_qs : bf.sum + b1k * w + 1 ≤ q + s := by
          have hp_le : p + 1 ≤ (kp + 1) * w + w := by
            by_cases hw4 : 4 ≤ w
            · have h4k : 4 * (kp + 1) + 4 ≤ (kp + 1) * w + w := by nlinarith only [hw4]
              clear * - hu_strict h2mxc hsb_eq hsc_eq hMy hy_w hw_lt_vp hvp_v hw4 h4k hkcp1 kcp; omega
            · have hw_eq3 : w = 3 := by clear * - hw3 hw4; omega
              have hsb5 : bf.sum = 5 := by clear * - hsb_eq hM2 hMy hy_w hw_eq3; omega
              by_cases hkcp1' : kcp = 1
              · rw [hw_eq3]; clear * - hkcp1' kcp; omega
              · have hkcp2 : 1 ≤ kcp - 1 := by clear * - hkcp1 hkcp1'; omega
                have hlast : vp = Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos) := by
                  have h1 := (hc_b _ (List.getElem_mem (Nat.sub_lt (List.length_pos_of_ne_nil hLc_ne) one_pos))).2
                  rcases List.getElem_of_mem hvp_in_Lc with ⟨i, hi, rfl⟩
                  have h2 := list_getElem_mono_of_pairwise hsc (by clear * - hi; omega : i ≤ Lc.length - 1) (by clear * - hi; omega)
                  clear * - h1 h2; omega
                have hlen_d : (Lc.drop (Lc.length - (kcp - 1))).length = kcp - 1 := by
                  simp only [List.length_drop]; clear * - hkcp_le hkcp2; omega
                have hne_d : Lc.drop (Lc.length - (kcp - 1)) ≠ [] := by
                  intro h; rw [h] at hlen_d; simp at hlen_d; clear * - hlen_d hkcp2; omega
                have hdl := (List.dropLast_append_getLast hne_d).symm
                have hgl : (Lc.drop (Lc.length - (kcp - 1))).getLast hne_d = vp := by
                  rw [List.getLast_eq_getElem, List.getElem_drop]
                  have hidx : Lc.length - (kcp - 1) + ((Lc.drop (Lc.length - (kcp - 1))).length - 1) = Lc.length - 1 := by
                    rw [hlen_d]; clear * - hkcp2 hkcp_le; omega
                  simp only [hidx]; exact hlast.symm
                rw [hgl] at hdl
                have hsum_d := congrArg List.sum hdl; simp only [List.sum_append, List.sum_singleton] at hsum_d
                have h2dl := list_length_mul_le_sum (L := (Lc.drop (Lc.length - (kcp - 1))).dropLast) (a := 2)
                  (fun z hz => hLc_ge2 z (List.mem_of_mem_drop (List.mem_of_mem_dropLast hz)))
                have hlen_dl : (Lc.drop (Lc.length - (kcp - 1))).dropLast.length = (kcp - 1) - 1 := by
                  rw [List.length_dropLast, hlen_d]
                have hmx_vp : 2 * (kcp - 1) + (vp - 2) ≤ maxSum Lc (kcp - 1) := by
                  dsimp only [maxSum]; clear * - hsum_d h2dl hlen_dl hkcp2 hw3 hw_lt_vp; omega
                rw [hw_eq3] at hu_strict ⊢
                clear * - hu_strict hmx_vp hsb5 hsc_eq hkcp2 hw_eq3 hw_lt_vp hvp_v kcp; omega
          clear * - hp_le hmul_b hLb_sum hb_sum hpqs; omega
        -- 3) minSum Lc (c1k + 1) + 1 ≤ q + s (i.e., p + 1 ≤ maxSum Lc (kcp - 1) + v)!
        have hc_le_qs : cf.sum + minSum Lc (c1k + 1) + 1 ≤ q + s := by
          have hp_le : p + 1 ≤ maxSum Lc (kcp - 1) + v := by
            by_cases hkp0 : kp = 0
            · have hkcp_eq : kcp = p - 3 := by dsimp only [kcp]; clear * - hkp0; omega
              by_cases hp4 : p = 4
              · have hq4' : q = 4 := by clear * - hp4 hq4 hqp; omega
                have hLc_len1 : Lc.length = 1 := by
                  have hLc_pos := List.length_pos_of_ne_nil hLc_ne
                  clear * - hcard hp4 hq4' hrb1 hLc_pos rb; omega
                have hrb_eq1 : rb = 1 := by clear * - hcard hp4 hq4' hLc_len1 rb; omega
                have hLc_le_v : Lc.sum ≤ v := by
                  have h1 := list_sum_le_length_mul (L := Lc) (a := v) (fun z hz => le_trans (hc_b z hz).2 hvp_v)
                  rw [hLc_len1, one_mul] at h1; exact h1
                have hw1_ge : 3 ≤ rb * w := by rw [hrb_eq1, one_mul]; exact hw3
                clear * - hLc_le_v hw1_ge hb_sum hLb_sum hc_sum hsb_eq hsc_eq hM2 hMy hw3 hp4; omega
              · clear * - h2mxc hkcp_eq hw3 hw_lt_vp hvp_v hq4 hqp hp4; omega
            · -- From hl_strict: bf.sum + kp * w + w - 1 < minSum Lc kcp + 1 ≤ maxSum Lc (kcp - 1) + v + 1!
              have hgc_c := h2_minSum_le_maxSum_pred_add_head hsc hkcp1 hkcp_le
              have hhd_le : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) ≤ v := le_trans (hc_b _ (List.getElem_mem _)).2 hvp_v
              -- Add (kp + 1) * w + 4 ≤ maxSum Lc (kcp - 1) + v and 2 * (kcp - 1) + v ≤ maxSum Lc (kcp - 1) + v!
              have h3k : 3 * (kp + 1) ≤ (kp + 1) * w := by nlinarith only [hw3]
              clear * - hl_strict hgc_c hhd_le hmul_k1 h2mxc h3k hsb_eq hsc_eq hM2 hMy hkp0 hw3 hw_lt_vp hvp_v kcp; omega
          clear * - hp_le hcmpl_c2 hc_sum hpqs hsc_eq; omega
        -- 4) q ≤ bf.sum + b1k * w + w - 1 and q ≤ maxSum Lc (c1k + 1) + v - 1!
        have h3b1 : 3 * b1k ≤ b1k * w := by nlinarith only [hw3]
        have h2c1 : 2 * c1k ≤ maxSum Lc c1k := maxSum_ge_two_mul hLc_ge2 (by clear * - c1k; omega)
        have h2c1p : 2 * (c1k + 1) ≤ maxSum Lc (c1k + 1) := maxSum_ge_two_mul hLc_ge2 (by clear * - hkcp1 hkcp_le c1k; omega)
        have hq_b : q ≤ bf.sum + b1k * w + w - 1 := by
          clear * - hcomp1 h3b1 h2c1 hrem_sum hsb_eq hM2 hMy hw3 hw_lt_vp hvp_v; omega
        have hq_c : q ≤ cf.sum + maxSum Lc (c1k + 1) + v - 1 := by
          clear * - hcomp2 hmn_le_mx_q h3b1 h2c1p hrem_sum hsc_eq hw3 hw_lt_vp hvp_v; omega
        have hov_q : max (max q (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + b1k * w + 1) (cf.sum + minSum Lc (c1k + 1) + 1)) ≤
            min (q + s) (min (bf.sum + b1k * w + w - 1) (cf.sum + maxSum Lc (c1k + 1) + v - 1)) := by
          clear * - hq_b hq_c hb_le_c_q hb_le_qs hc_le_qs hcomp1 hmn_c_q hmn_le_mx_q hsb_eq hsc_eq hM2 hMy hw3 hw_lt_vp hvp_v hs1; omega
        exact hsolve_ov p q b1k (c1k + 1) (by clear * - hq4 hqp; omega) hq4 hpqs (by clear * - b1k; omega) (by clear * - hkcp1 hkcp_le c1k; omega)
          (by clear * - hrem_sum hq4; omega) hov_q
    · -- bf.card = 1, cf.card = 1! Here 9 ≤ w + v; derive v - 2 ≤ Lc[0] (or solve the q = 4, w = 4, v = 5 corner) and call h2_c2_allw_opwb_finish!
      have hwv9 : 9 ≤ w + v := hwv9_if (by rcases h11 with ⟨_, hcf, _⟩ | ⟨_, hcf, _⟩ <;> simp [hcf])
      set b1k := rb - (kp + 1)
      set c1k := Lc.length - kcp
      have hrem_sum : b1k + c1k = q - 4 := by clear * - hcard hkp_le hkcp_le hkcp1; omega
      have hcmpl_c1 : minSum Lc kcp + maxSum Lc c1k = Lc.sum := minSum_add_maxSum_compl Lc hkcp_le
      have hmul_b : (kp + 1) * w + b1k * w = rb * w := by rw [← Nat.add_mul]; congr 1; clear * - hkp_le b1k; omega
      have hmul_k1 : (kp + 1) * w = kp * w + w := by ring
      have h3b1 : 3 * b1k ≤ b1k * w := by nlinarith only [hw3]
      have h2c1 : 2 * c1k ≤ maxSum Lc c1k := maxSum_ge_two_mul hLc_ge2 (by clear * - c1k; omega)
      have hhi_not_clip_c : cf.sum + minSum Lc kcp + 1 ≤ p + s := by
        by_contra hgt
        have hc1_le : maxSum Lc c1k + v ≤ q := by clear * - hgt hcmpl_c1 hc_sum hpqs; omega
        have hb1_le : b1k * w + w ≤ q + 1 := by
          by_cases h1 : p + s < bf.sum + (kp + 1) * w + 1
          · clear * - h1 hmul_b hLb_sum hb_sum hpqs; omega
          · have hu' : cf.sum + maxSum Lc (p - 3 - (kp + 1)) + v - 1 < bf.sum + (kp + 1) * w + 1 := by
              clear * - hfail_u hDlo_not_b h1; omega
            have hgc_c := h2_minSum_le_maxSum_pred_add_head hsc hkcp1 hkcp_le
            have hhd_le : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) ≤ v := le_trans (hc_b _ (List.getElem_mem _)).2 hvp_v
            rw [show p - 3 - (kp + 1) = kcp - 1 by clear * - hkcp1 kcp; omega] at hu'
            clear * - hgt hu' hgc_c hhd_le hmul_b hLb_sum hb_sum hcmpl_c1 hc_sum hpqs; omega
        clear * - hb1_le hc1_le h3b1 h2c1 hrem_sum hwv9 hw_lt_vp hvp_v hq4; omega
      have hfinish_v2 : v - 2 ≤ Lc[0]'(List.length_pos_of_ne_nil hLc_ne) →
          ∃ X Y Z : Perm (Fin d),
            fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
            fullCycleType Y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
            fullCycleType Z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
            X * Y * Z = 1 ∧ Transitive X Y Z := by
        intro hLc0_ge
        have hLc_ge : ∀ z ∈ Lc, v - 2 ≤ z := fun z hz => by
          rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
          exact le_trans hLc0_ge (list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi)
        rcases h11 with ⟨hbf_eq, hcf_eq, hyv⟩ | ⟨hbf_eq, hcf_eq, hyw⟩
        · have hM_lt_w : M < w := by
            rcases hb_nc with ⟨u, hu, t, ht, hut⟩
            have htw : t ≤ w := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
              rcases Multiset.mem_add.mp ht' with h1 | h2; exact hbf_w t h1; exact (hb_b t (Multiset.mem_coe.mp h2)).2
            rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hut htw; omega)
            rcases Multiset.mem_add.mp hu' with h1 | h2
            · rw [hbf_eq] at h1; simp at h1; clear * - h1 hut htw; omega
            · rw [hLb_allw u (Multiset.mem_coe.mp h2)] at hut; clear * - hut htw; omega
          rw [hbf_eq, hLb_ms] at hb_nc hsp2 ⊢
          rw [hcf_eq] at hc_nc hsp2 ⊢
          simp only [Multiset.singleton_add] at hb_nc hc_nc hsp2 ⊢
          exact h2_c2_allw_opwb_finish hq4 hqp hs1 hpqs hsc hLc_ne hrb1 hw3 hw_lt_vp hvp_v hwv9
            hM2 hMy hndvd (Or.inl ⟨rfl, rfl⟩) hM_lt_w hyv hc_b hLc_ge
            (by rw [hcf_eq, Multiset.singleton_add] at hvp_in_c; exact hvp_in_c)
            hb_nc hc_nc hsp2 (by rw [hbf_eq, Multiset.sum_singleton, hLb_sum] at hb_sum; exact hb_sum)
            (by rw [hcf_eq, Multiset.sum_singleton] at hc_sum; exact hc_sum) hcard
        · have hy_lt_w : y < w := by
            rcases hb_nc with ⟨u, hu, t, ht, hut⟩
            have htw : t ≤ w := by
              rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
              rcases Multiset.mem_add.mp ht' with h1 | h2; exact hbf_w t h1; exact (hb_b t (Multiset.mem_coe.mp h2)).2
            rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hut htw; omega)
            rcases Multiset.mem_add.mp hu' with h1 | h2
            · rw [hbf_eq] at h1; simp at h1; clear * - h1 hut htw; omega
            · rw [hLb_allw u (Multiset.mem_coe.mp h2)] at hut; clear * - hut htw; omega
          rw [hbf_eq, hLb_ms] at hb_nc hsp2 ⊢
          rw [hcf_eq] at hc_nc hsp2 ⊢
          simp only [Multiset.singleton_add] at hb_nc hc_nc hsp2 ⊢
          exact h2_c2_allw_opwb_finish hq4 hqp hs1 hpqs hsc hLc_ne hrb1 hw3 hw_lt_vp hvp_v hwv9
            hM2 hMy hndvd (Or.inr ⟨rfl, rfl⟩) hy_lt_w (by clear * - hMy hw_lt_vp hyw; omega) hc_b hLc_ge
            (by rw [hcf_eq, Multiset.singleton_add] at hvp_in_c; exact hvp_in_c)
            hb_nc hc_nc hsp2 (by rw [hbf_eq, Multiset.sum_singleton, hLb_sum] at hb_sum; exact hb_sum)
            (by rw [hcf_eq, Multiset.sum_singleton] at hc_sum; exact hc_sum) hcard
      by_cases hclip_b : p + s < bf.sum + (kp + 1) * w + 1
      · have hb1_le : b1k * w + w ≤ q := by clear * - hclip_b hmul_b hLb_sum hb_sum hpqs; omega
        have hl' : bf.sum + kp * w + w - 1 < cf.sum + minSum Lc kcp + 1 := by
          clear * - hfail_l hDlo_not_c hhi_not_clip_c; omega
        have hc1_le : maxSum Lc c1k + v ≤ q + 1 := by
          clear * - hclip_b hl' hmul_k1 hmul_b hLb_sum hb_sum hcmpl_c1 hc_sum hpqs; omega
        have hcorner : b1k = 0 ∧ c1k = 0 ∧ q = 4 ∧ w = 4 ∧ v = 5 := by
          clear * - hb1_le hc1_le h3b1 h2c1 hrem_sum hwv9 hw_lt_vp hvp_v hq4; omega
        rcases hcorner with ⟨hb10, hc10, hq_eq4, hw_eq4, hv_eq5⟩
        by_cases hLc0_ge : v - 2 ≤ Lc[0]'(List.length_pos_of_ne_nil hLc_ne)
        · exact hfinish_v2 hLc0_ge
        · have hLc0_eq2 : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = 2 := by
            have h1 := hLc_ge2 _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))
            clear * - h1 hLc0_ge hv_eq5; omega
          have hM_eq2 : M = 2 := by
            have h1 := (hc_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))).1
            clear * - h1 hLc0_eq2 hM2; omega
          have hmn1 : minSum Lc 1 = 2 := by
            have htake : Lc.take 1 = [Lc[0]'(List.length_pos_of_ne_nil hLc_ne)] := by
              cases Lc with | nil => exact absurd rfl hLc_ne | cons a t => rfl
            simp [minSum, htake, hLc0_eq2]
          have hmx1_ge2 : 2 ≤ maxSum Lc 1 := by
            have h1 := minSum_le_maxSum hsc (by have h := List.length_pos_of_ne_nil hLc_ne; clear * - h; omega : 1 ≤ Lc.length)
            clear * - h1 hmn1; omega
          rcases h11 with ⟨hbf_eq, hcf_eq, hyv⟩ | ⟨hbf_eq, hcf_eq, hyw⟩
          · -- bf = {2}, cf = {y} with 3 ≤ y ≤ 5: for p ≥ 5, (k_q = 1, kc_q = 0) at f2 = q = 4 overlaps; p = 4 is the unique d = 10 mirror corner!
            have hsb2 : bf.sum = 2 := by rw [hbf_eq, hM_eq2, Multiset.sum_singleton]
            have hsc_y : cf.sum = y := by rw [hcf_eq, Multiset.sum_singleton]
            have h4rb : rb * w = 4 * rb := by rw [hw_eq4]; ring
            by_cases hp5 : 5 ≤ p
            · have hs_ge3 : 3 ≤ s := by
                have h2Lc : 2 * Lc.length ≤ Lc.sum := by
                  have h1 := list_length_mul_le_sum (L := Lc) (a := 2) hLc_ge2; clear * - h1; omega
                clear * - h2Lc h4rb hb_sum hLb_sum hc_sum hpqs hcard hq_eq4 hw_eq4 hv_eq5 hsb2 hsc_y hM_eq2 hMy hp5 rb; omega
              have hov_q : max (max q (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + 1 * w + 1) (cf.sum + minSum Lc 0 + 1)) ≤
                  min (q + s) (min (bf.sum + 1 * w + w - 1) (cf.sum + maxSum Lc 0 + v - 1)) := by
                simp only [minSum, maxSum, List.take_zero, List.sum_nil, add_zero, one_mul, Nat.sub_zero, List.drop_length]
                clear * - hq_eq4 hw_eq4 hv_eq5 hsb2 hsc_y hM_eq2 hMy hyv hvp_v hs_ge3; omega
              exact hsolve_ov p q 1 0 (by clear * - hq4 hqp; omega) hq4 hpqs hrb1 (Nat.zero_le _) (by clear * - hq_eq4; omega) hov_q
            · have hp_eq4 : p = 4 := by clear * - hp5 hq_eq4 hqp; omega
              have hrb_eq1 : rb = 1 := by
                have hLc_pos := List.length_pos_of_ne_nil hLc_ne
                clear * - hcard hp_eq4 hq_eq4 hrb1 hLc_pos rb; omega
              have hLc_len1 : Lc.length = 1 := by clear * - hcard hp_eq4 hq_eq4 hrb_eq1 rb; omega
              have hd_eq10 : d = 10 := by clear * - hb_sum hLb_sum h4rb hsb2 hrb_eq1 hw_eq4; omega
              have hs_eq2 : s = 2 := by clear * - hpqs hp_eq4 hq_eq4 hd_eq10; omega
              have hLc_eq2 : Lc = [2] := by
                rcases List.length_eq_one_iff.mp hLc_len1 with ⟨u, hu⟩
                have hu2 : u = 2 := by
                  have h0 := hLc0_eq2; simp only [hu, List.getElem_cons_zero] at h0; exact h0
                rw [hu, hu2]
              have hy_eq3 : y = 3 := by
                rw [hLc_eq2, List.sum_singleton] at hc_sum; clear * - hc_sum hsc_y hv_eq5 hd_eq10; omega
              have hLb_eq4 : Lb = [4] := by
                have h1 : Lb.length = 1 := hrb_eq1
                rcases List.length_eq_one_iff.mp h1 with ⟨u, hu⟩
                have hu4 : u = 4 := by rw [hw_eq4] at hLb_allw; exact hLb_allw u (hu ▸ List.mem_cons_self)
                rw [hu, hu4]
              have hpair := h2_swap_bc (h2_c2_opwb_finish_pair (d := 10) (p := 4) (q := 4) (s := 2) (wp := 3) (w := 5) (vp := 4) (v := 4)
                (Lb2 := [2]) (Lc2 := [2]) (b1 := 0) (b2 := {2}) (c1 := {2}) (c2 := 0)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by intro x hx; simp at hx; omega) (by intro z hz; simp at hz; omega)
                (by decide) (by decide) (by decide) (by simp) (by simp) (by simp) (by simp) (by simp))
              rw [hp_eq4, hq_eq4, hs_eq2, hw_eq4, hv_eq5, hbf_eq, hcf_eq, hM_eq2, hy_eq3, hLb_eq4, hLc_eq2]
              subst hd_eq10
              refine h2_real_cast rfl rfl ?_ ?_ hpair
              · simp only [Multiset.singleton_add, Multiset.coe_singleton]; congr 1; exact Multiset.cons_swap 4 2 0
              · simp [Multiset.singleton_add]
          · -- bf = {y}, cf = {2} with y = 3 (as 2 < y < w = 4): (k_q = 0, kc_q = 1) at f2 = q = 4 overlaps at d2 = 5!
            have hy_lt_w : y < w := by
              rcases hb_nc with ⟨u, hu, t, ht, hut⟩
              have htw : t ≤ w := by
                rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
                rcases Multiset.mem_add.mp ht' with h1 | h2; exact hbf_w t h1; exact (hb_b t (Multiset.mem_coe.mp h2)).2
              rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hut htw; omega)
              rcases Multiset.mem_add.mp hu' with h1 | h2
              · rw [hbf_eq] at h1; simp at h1; clear * - h1 hut htw; omega
              · rw [hLb_allw u (Multiset.mem_coe.mp h2)] at hut; clear * - hut htw; omega
            have hsb3 : bf.sum = 3 := by rw [hbf_eq, Multiset.sum_singleton]; clear * - hM_eq2 hMy hy_lt_w hw_eq4; omega
            have hsc2 : cf.sum = 2 := by rw [hcf_eq, hM_eq2, Multiset.sum_singleton]
            have hov_q : max (max q (max (bf.sum + 1) (cf.sum + 1))) (max (bf.sum + 0 * w + 1) (cf.sum + minSum Lc 1 + 1)) ≤
                min (q + s) (min (bf.sum + 0 * w + w - 1) (cf.sum + maxSum Lc 1 + v - 1)) := by
              simp only [zero_mul, add_zero]
              clear * - hq_eq4 hw_eq4 hv_eq5 hsb3 hsc2 hmn1 hmx1_ge2 hs1; omega
            exact hsolve_ov p q 0 1 (by clear * - hq4 hqp; omega) hq4 hpqs (Nat.zero_le _) (List.length_pos_of_ne_nil hLc_ne)
              (by clear * - hq_eq4; omega) hov_q
      · have hu_strict : cf.sum + maxSum Lc (kcp - 1) + v - 1 < bf.sum + (kp + 1) * w + 1 := by
          rw [show kcp - 1 = p - 3 - (kp + 1) by clear * - hkcp1 kcp; omega]; clear * - hfail_u hDlo_not_b hclip_b; omega
        have hl_strict : bf.sum + kp * w + w - 1 < cf.sum + minSum Lc kcp + 1 := by
          clear * - hfail_l hDlo_not_c hhi_not_clip_c; omega
        have hgc_c := h2_minSum_le_maxSum_pred_add_head hsc hkcp1 hkcp_le
        exact hfinish_v2 (by clear * - hu_strict hl_strict hgc_c hmul_k1; omega)

private lemma h4_r1_extract_ordered {b c : Multiset ℕ} {w wp v vp : ℕ}
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hb_r3 : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hw : w ∈ b) (hw_le : ∀ x ∈ b, x ≤ w) (hwp : wp ∈ b.erase w) (hwp_le : ∀ x ∈ b.erase w, x ≤ wp)
    (hv : v ∈ c) (hv_le : ∀ y ∈ c, y ≤ v) (hvp : vp ∈ c.erase v) (hvp_le : ∀ y ∈ c.erase v, y ≤ vp) :
    ∃ (Lb0 Lc0 : List ℕ),
      b = w ::ₘ (Lb0 : Multiset ℕ) ∧ c = v ::ₘ (Lc0 : Multiset ℕ) ∧
      (Lb0 : Multiset ℕ) = b.erase w ∧ (Lc0 : Multiset ℕ) = c.erase v ∧
      Lb0.Pairwise (· ≤ ·) ∧ Lc0.Pairwise (· ≤ ·) ∧
      Lb0 ≠ [] ∧ Lc0 ≠ [] ∧
      3 ≤ wp ∧ wp ≤ w ∧ vp ≤ v ∧
      (∀ x ∈ Lb0, 2 ≤ x ∧ x ≤ wp) ∧ (∀ y ∈ Lc0, 2 ≤ y ∧ y ≤ vp) ∧
      wp ∈ Lb0 ∧ vp ∈ Lc0 := by
  set Lb0 := (b.erase w).sort (· ≤ ·)
  set Lc0 := (c.erase v).sort (· ≤ ·)
  have hsb0 : Lb0.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hsc0 : Lc0.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb0_eq : (Lb0 : Multiset ℕ) = b.erase w := Multiset.sort_eq _ _
  have hLc0_eq : (Lc0 : Multiset ℕ) = c.erase v := Multiset.sort_eq _ _
  have hb_eq : b = w ::ₘ (Lb0 : Multiset ℕ) := by rw [hLb0_eq, Multiset.cons_erase hw]
  have hc_eq : c = v ::ₘ (Lc0 : Multiset ℕ) := by rw [hLc0_eq, Multiset.cons_erase hv]
  have hLb0_ne : Lb0 ≠ [] := fun h0 => by
    have h := congrArg Multiset.card hb_eq; rw [h0] at h; simp at h; omega
  have hLc0_ne : Lc0 ≠ [] := fun h0 => by
    have h := congrArg Multiset.card hc_eq; rw [h0] at h; simp at h; omega
  have hwp_mem : wp ∈ Lb0 := Multiset.mem_coe.mp (hLb0_eq.symm ▸ hwp)
  have hvp_mem : vp ∈ Lc0 := Multiset.mem_coe.mp (hLc0_eq.symm ▸ hvp)
  have hLb0_b : ∀ x ∈ Lb0, 2 ≤ x ∧ x ≤ wp := fun x hx =>
    ⟨hb2 x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)),
     hwp_le x (hLb0_eq ▸ Multiset.mem_coe.mpr hx)⟩
  have hLc0_b : ∀ y ∈ Lc0, 2 ≤ y ∧ y ≤ vp := fun y hy =>
    ⟨hc2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)),
     hvp_le y (hLc0_eq ▸ Multiset.mem_coe.mpr hy)⟩
  have hwp3 : 3 ≤ wp := by
    by_contra hlt
    have hfilt : (Lb0 : Multiset ℕ).filter (3 ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by have := (hLb0_b x (Multiset.mem_coe.mp hx)).2; omega)
    rw [hb_eq, Multiset.filter_cons, hfilt] at hb_r3
    split_ifs at hb_r3 <;> simp at hb_r3
  exact ⟨Lb0, Lc0, hb_eq, hc_eq, hLb0_eq, hLc0_eq, hsb0, hsc0, hLb0_ne, hLc0_ne, hwp3,
    hw_le wp (Multiset.mem_of_mem_erase hwp), hv_le vp (Multiset.mem_of_mem_erase hvp),
    hLb0_b, hLc0_b, hwp_mem, hvp_mem⟩

/-- Master Piece C2 theorem: solves EVERY genus-1 triple `(p, q, 1^s)` with `9 ≤ d`, `4 ≤ q ≤ p`,
    `1 ≤ s`, `2 ≤ r3(b)`, `2 ≤ r3(c)`, both `b, c` non-constant, and `max(spread b, spread c) ≥ 2`! -/
private lemma h2_piece_c2_after_extract_h2 {d p q s M0 y w wp v vp : ℕ}
    {Lb Lc : List ℕ} {bf cf : Multiset ℕ}
    (hd9 : 9 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb_b : ∀ x ∈ Lb, M0 ≤ x ∧ x ≤ wp) (hc_b : ∀ z ∈ Lc, M0 ≤ z ∧ z ≤ vp)
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_lt_vp : wp < vp) (hwp_s : wp - 3 ≤ s)
    (hM2 : 2 ≤ M0) (hMy : M0 < y) (hndvd : ¬ M0 ∣ y)
    (hM_in : M0 ∈ bf + cf) (hy_in : y ∈ bf + cf)
    (hbf_M : ∀ x ∈ bf, M0 ≤ x) (hcf_M : ∀ z ∈ cf, M0 ≤ z)
    (hbf_wp : ∀ x ∈ bf, x ≤ wp) (hcf_vp : ∀ z ∈ cf, z ≤ vp)
    (hbf_cf_card : bf.card + cf.card = 2)
    (hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ)) (hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ))
    (hb3' : 3 ≤ (w ::ₘ (bf + (Lb : Multiset ℕ))).card)
    (hc3' : 3 ≤ (v ::ₘ (cf + (Lc : Multiset ℕ))).card)
    (hb_nc' : ∃ x₁ ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ x₂ ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), x₁ < x₂)
    (hc_nc' : ∃ y₁ ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ y₂ ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), y₁ < y₂)
    (hsp2' : (∃ x₁ ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), ∃ x₂ ∈ (w ::ₘ (bf + (Lb : Multiset ℕ))), x₁ + 2 ≤ x₂) ∨
      (∃ y₁ ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), ∃ y₂ ∈ (v ::ₘ (cf + (Lc : Multiset ℕ))), y₁ + 2 ≤ y₂))
    (hb_sum : bf.sum + Lb.sum + w = d) (hc_sum : cf.sum + Lc.sum + v = d)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hcases_raw :
      (bf = {M0, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M0} ∧ cf = {y} ∧ y ≤ vp ∧ ∀ x ∈ Lb, M0 ∣ x) ∨
      (bf = {y} ∧ cf = {M0} ∧ y ≤ wp ∧ ∀ x ∈ Lb, M0 < x) ∨
      (bf = 0 ∧ cf = {M0, y} ∧ y ≤ vp ∧ ∀ x ∈ Lb, 2 * M0 ≤ x ∨ y ≤ x))
    (hcases_3 :
      (bf = {M0, y} ∧ cf = 0 ∧ y ≤ wp) ∨
      (bf = {M0} ∧ cf = {y} ∧ y ≤ vp) ∨
      (bf = {y} ∧ cf = {M0} ∧ y ≤ wp) ∨
      (bf = 0 ∧ cf = {M0, y} ∧ y ≤ vp))
    (hbf0_M : bf = 0 → ∀ x ∈ Lb, 2 * M0 ≤ x ∨ y ≤ x)
    (h2_in_bf_if : 2 ∈ Lb → 2 ∈ bf)
    (hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M0} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos))
    (hcf0_eq : cf = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
      fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsolve_allw : Lb ≠ [] → (∀ x ∈ Lb, x = w) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hLb_ne hLb_allw
    have hwp_eq_w : wp = w := by
      rcases List.exists_mem_of_ne_nil _ hLb_ne with ⟨u, hu⟩
      have h1 := hLb_allw u hu; have h2 := (hb_b u hu).2; omega
    have hcases_w : (bf = {M0, y} ∧ cf = 0 ∧ y ≤ w) ∨ (bf = {M0} ∧ cf = {y} ∧ y ≤ vp) ∨ (bf = {y} ∧ cf = {M0} ∧ y ≤ w) := by
      rcases hcases_3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨hbf0, _, _⟩
      · exact Or.inl ⟨h1, h2, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)
      · exfalso
        rcases hb_nc' with ⟨u, hu, t, ht, hut⟩
        have htw : t ≤ w := by
          rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
          rw [hbf0, zero_add] at ht'; rw [hLb_allw t (Multiset.mem_coe.mp ht')]
        rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
        rw [hbf0, zero_add] at hu'; rw [hLb_allw u (Multiset.mem_coe.mp hu')] at hut; omega
    have hwv9_if : cf ≠ 0 → 9 ≤ w + v := by
      intro hcf_ne
      by_contra hlt
      have hw_eq3 : w = 3 := by omega
      have h2_in_b : 2 ∈ bf + (Lb : Multiset ℕ) := by
        rcases hb_nc' with ⟨u, hu, t, ht, hut⟩
        have htw : t ≤ 3 := by
          rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
          rcases Multiset.mem_add.mp ht' with h1 | h2; have := hbf_wp t h1; omega; have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
        rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
        have hu2 : 2 ≤ u := by
          rcases Multiset.mem_add.mp hu' with h1 | h2; exact le_trans hM2 (hbf_M u h1); exact le_trans hM2 (hb_b u (Multiset.mem_coe.mp h2)).1
        rwa [show u = 2 by omega] at hu'
      have h2_in_bf : 2 ∈ bf := by
        rcases Multiset.mem_add.mp h2_in_b with h1 | h2; exact h1
        have := hLb_allw 2 (Multiset.mem_coe.mp h2); omega
      have hM0_2 : M0 = 2 := by have := hbf_M 2 h2_in_bf; omega
      have h3_in_Lb : 3 ∈ Lb := by
        rcases List.exists_mem_of_ne_nil _ hLb_ne with ⟨u, hu⟩
        rw [← hw_eq3, ← hLb_allw u hu]; exact hu
      rcases hcases_raw with ⟨_, hcf0, _⟩ | ⟨_, _, _, hLb_Mdvd⟩ | ⟨hbf_y, _, _, _⟩ | ⟨hbf0, _, _, _⟩
      · exact hcf_ne hcf0
      · have h3d := hLb_Mdvd 3 h3_in_Lb; rw [hM0_2] at h3d; omega
      · rw [hbf_y] at h2_in_bf; simp at h2_in_bf; clear * - h2_in_bf hM2 hMy; omega
      · rw [hbf0] at h2_in_bf; simp at h2_in_bf
    exact h2_c2_allw_side hq4 hqp hs1 hpqs hsb hsc hLb_ne hLb_allw
      (hwp_eq_w ▸ hb_b) hc_b (by clear * - hwp3 hwp_eq_w; omega) (by clear * - hwp_lt_vp hwp_eq_w; omega) hvp_v (by clear * - hwp_s hwp_eq_w; omega)
      hM2 hMy hndvd hM_in hy_in hbf_M hcf_M (hwp_eq_w ▸ hbf_wp) hcf_vp hbf_cf_card
      (hwp_eq_w ▸ hwp_in_b) hvp_in_c hb3' hc3' hb_nc' hc_nc' hsp2' hb_sum hc_sum hcard
      hcases_w hwv9_if hLb0_vp
  have hsolve_allv : Lc ≠ [] → (∀ z ∈ Lc, z = v) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro _ hLc_allv
    exfalso
    rcases hc_nc' with ⟨u, hu, t, ht, hut⟩
    have htv : t ≤ v := by
      rcases Multiset.mem_cons.mp ht with rfl | ht'
      · exact le_rfl
      · rw [hcf0_eq, zero_add] at ht'
        exact le_of_eq (hLc_allv t (Multiset.mem_coe.mp ht'))
    rcases Multiset.mem_cons.mp hu with rfl | hu'
    · omega
    · rw [hcf0_eq, zero_add] at hu'
      have := hLc_allv u (Multiset.mem_coe.mp hu')
      omega
  have hdispatch_deg : (Lb ≠ [] ∧ ∀ x ∈ Lb, x = w) ∨ (Lc ≠ [] ∧ ∀ z ∈ Lc, z = v) ∨
      (Lb ≠ [] ∧ Lc ≠ [] ∧ (∀ x ∈ Lb, w - 1 ≤ x) ∧ (∀ z ∈ Lc, v - 1 ≤ z)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = w ::ₘ (bf + (Lb : Multiset ℕ)) ∧
        fullCycleType z = v ::ₘ (cf + (Lc : Multiset ℕ)) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hdeg
    by_cases hLb_allw : Lb ≠ [] ∧ ∀ x ∈ Lb, x = w
    · exact hsolve_allw hLb_allw.1 hLb_allw.2
    · by_cases hLc_allv : Lc ≠ [] ∧ ∀ z ∈ Lc, z = v
      · exact hsolve_allv hLc_allv.1 hLc_allv.2
      · rcases hdeg with h | h | ⟨hLb_ne, hLc_ne, hLb_sp1, hLc_sp1⟩
        · exact absurd h hLb_allw
        · exact absurd h hLc_allv
        · have hLb_not_allw : ¬ ∀ x ∈ Lb, x = w := fun h => hLb_allw ⟨hLb_ne, h⟩
          have hLc_not_allv : ¬ ∀ z ∈ Lc, z = v := fun h => hLc_allv ⟨hLc_ne, h⟩
          have hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = w - 1 := by
            push Not at hLb_not_allw; rcases hLb_not_allw with ⟨u, hu, huw⟩
            rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
            have h1 := list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
            have h2 := hLb_sp1 _ (List.getElem_mem (List.length_pos_of_ne_nil hLb_ne))
            have h3 := (hb_b _ (List.getElem_mem hi)).2; omega
          have hLc_hd : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = v - 1 := by
            push Not at hLc_not_allv; rcases hLc_not_allv with ⟨u, hu, huv⟩
            rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
            have h1 := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
            have h2 := hLc_sp1 _ (List.getElem_mem (List.length_pos_of_ne_nil hLc_ne))
            have h3 := (hc_b _ (List.getElem_mem hi)).2; omega
          have hw4 : 4 ≤ w := by
            by_contra hlt; have hw_eq3 : w = 3 := by omega
            have h2_in_Lb : 2 ∈ Lb := by
              have h := List.getElem_mem (List.length_pos_of_ne_nil hLb_ne); rw [hLb_hd, hw_eq3] at h; exact h
            have hM0_2 : M0 = 2 := by have := (hb_b 2 h2_in_Lb).1; omega
            rcases hcases_raw with ⟨hbf_eq, hcf_eq, hywp⟩ | ⟨hbf_eq, _, _, hLb_Mdvd⟩ | ⟨_, _, _, hLb_Mlt⟩ | ⟨_, _, _, hbf0_M⟩
            · have hy3 : y = 3 := by omega
              rcases hsp2' with ⟨u, hu, t, ht, hut⟩ | ⟨u, hu, t, ht, hut⟩
              · have ht3 : t ≤ 3 := by
                  rcases Multiset.mem_cons.mp ht with rfl | ht'; omega
                  rw [hbf_eq] at ht'; rcases Multiset.mem_add.mp ht' with h1 | h2
                  · simp at h1; rcases h1 with rfl | rfl <;> omega
                  · have := (hb_b t (Multiset.mem_coe.mp h2)).2; omega
                have hu2 : 2 ≤ u := by
                  rcases Multiset.mem_cons.mp hu with rfl | hu'; (clear * - hw_eq3; omega)
                  rcases Multiset.mem_add.mp hu' with h1 | h2
                  · exact le_trans hM2 (hbf_M u h1)
                  · exact le_trans hM2 (hb_b u (Multiset.mem_coe.mp h2)).1
                clear * - hu2 hut ht3; omega
              · have ht_v : t ≤ v := by
                  rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
                  rw [hcf_eq, zero_add] at ht'; exact le_trans (hc_b t (Multiset.mem_coe.mp ht')).2 hvp_v
                have hu_v1 : v - 1 ≤ u := by
                  rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
                  rw [hcf_eq, zero_add] at hu'; exact hLc_sp1 u (Multiset.mem_coe.mp hu')
                omega
            · have h3_in_Lb : 3 ∈ Lb := by
                have hwp3_eq : wp = 3 := by omega
                have h3m : 3 ∈ bf + (Lb : Multiset ℕ) := hwp3_eq ▸ hwp_in_b
                rw [hbf_eq, hM0_2] at h3m
                rcases Multiset.mem_add.mp h3m with h1 | h2; simp at h1; exact Multiset.mem_coe.mp h2
              have := hLb_Mdvd 3 h3_in_Lb; rw [hM0_2] at this; omega
            · have := hLb_Mlt 2 h2_in_Lb; omega
            · have := hbf0_M 2 h2_in_Lb; omega
          exact h2_c2_sp1 hq4 hqp hs1 hpqs hsb hsc hLb_ne hLc_ne hb_b hc_b
            (fun x hx => ⟨hLb_sp1 x hx, le_trans (hb_b x hx).2 hwp_w⟩)
            (fun z hz => ⟨hLc_sp1 z hz, le_trans (hc_b z hz).2 hvp_v⟩)
            hLb_hd hLc_hd hwp3 hwp_w hvp_v hwp_lt_vp hwp_s hw4
            hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_wp hcf_vp hbf_cf_card
            hwp_in_b hvp_in_c hb3' hc3' hb_nc' hc_nc' hsp2' hb_sum hc_sum hcard
            hcases_3 hbf0_M hLb0_vp
  -- Now run w + v ≤ 8 vs 9 ≤ w + v!
  by_cases hwv8 : w + v ≤ 8
  · rcases h2_c2_wv9 hd9 hq4 hqp hs1 hpqs hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwv8
        hM2 hMy hbf_M hcf_M hbf_wp hcf_vp hbf_cf_card hwp_in_b hvp_in_c
        hb_nc' hc_nc' hsp2' hb_sum hc_sum hcard h2_in_bf_if with hsol | hdeg
    · exact hsol
    · exact hdispatch_deg hdeg
  · have hwv9 : 9 ≤ w + v := by omega
    by_cases hLb_allw : Lb ≠ [] ∧ ∀ x ∈ Lb, x = w
    · exact hdispatch_deg (Or.inl hLb_allw)
    · by_cases hLc_allv : Lc ≠ [] ∧ ∀ z ∈ Lc, z = v
      · exact hdispatch_deg (Or.inr (Or.inl hLc_allv))
      · by_cases hsp1 : Lb ≠ [] ∧ Lc ≠ [] ∧ (∀ x ∈ Lb, w - 1 ≤ x) ∧ (∀ z ∈ Lc, v - 1 ≤ z)
        · exact hdispatch_deg (Or.inr (Or.inr hsp1))
        · -- GC-valid (including EMPTY_REM)! Run h2_c2_gc_nondeg + h2_c2_fixed_eq_solve!
          have hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w := by
            by_cases h0 : Lb = []; exact Or.inl h0
            right; by_contra hall; push Not at hall
            exact hLb_allw ⟨h0, fun x hx => le_antisymm (le_trans (hb_b x hx).2 hwp_w) (hall x hx)⟩
          have hnot_all_c : Lc = [] ∨ ∃ z ∈ Lc, z < v := by
            by_cases h0 : Lc = []; exact Or.inl h0
            right; by_contra hall; push Not at hall
            exact hLc_allv ⟨h0, fun z hz => le_antisymm (le_trans (hc_b z hz).2 hvp_v) (hall z hz)⟩
          have hnot_sp1 : Lb = [] ∨ Lc = [] ∨ (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ z ∈ Lc, z + 2 ≤ v) := by
            by_cases h0b : Lb = []; exact Or.inl h0b
            by_cases h0c : Lc = []; exact Or.inr (Or.inl h0c)
            right; right; by_contra hno; push Not at hno
            exact hsp1 ⟨h0b, h0c, fun x hx => by have := hno.1 x hx; omega, fun z hz => by have := hno.2 z hz; omega⟩
          have hcases_gc :
              (bf = {M0, y} ∧ cf = 0 ∧ y ≤ wp ∧ (Lb ≠ [] ∨ 3 ≤ Lc.length + 1)) ∨
              (bf = {M0} ∧ cf = {y} ∧ y ≤ vp) ∨
              (bf = {y} ∧ cf = {M0} ∧ y ≤ wp) ∨
              (bf = 0 ∧ cf = {M0, y} ∧ y ≤ vp ∧ (∀ x ∈ Lb, 2 * M0 ≤ x ∨ y ≤ x) ∧
                (∃ x ∈ Lb, x < w) ∧ (Lc ≠ [] ∨ 3 ≤ Lb.length + 1)) := by
            rcases hcases_raw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, h4⟩
            · exact Or.inl ⟨h1, h2, h3, Or.inr (by rw [h2, zero_add] at hc3'; simp only [Multiset.card_cons, Multiset.coe_card] at hc3'; omega)⟩
            · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
            · have hblt : ∃ x ∈ Lb, x < w := by
                rcases hb_nc' with ⟨u, hu, t, ht, hut⟩
                have htw : t ≤ w := by
                  rcases Multiset.mem_cons.mp ht with rfl | ht'; exact le_rfl
                  rw [h1, zero_add] at ht'; exact le_trans (hb_b t (Multiset.mem_coe.mp ht')).2 hwp_w
                rcases Multiset.mem_cons.mp hu with rfl | hu'; omega
                rw [h1, zero_add] at hu'; exact ⟨u, Multiset.mem_coe.mp hu', lt_of_lt_of_le hut htw⟩
              exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, hblt,
                Or.inr (by rw [h1, zero_add] at hb3'; simp only [Multiset.card_cons, Multiset.coe_card] at hb3'; omega)⟩))
          rcases h2_c2_gc_nondeg hq4 hqp hs1 hpqs hsb hsc hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwv9
              hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hb_sum hc_sum hcard hbf_cf_card
              hnot_all_b hnot_all_c hnot_sp1 hcases_gc hLb0_vp with
            hsol | ⟨kb, kc, hkb_le, hkc_le, hkkc, hmn_mx, heq, _⟩
          · exact hsol
          · exact h2_real_cast rfl (Multiset.cons_swap q p _) rfl rfl
              (h2_c2_fixed_eq_solve hq4 (by clear * - hq4 hqp; omega) hs1 (by clear * - hpqs; omega) hsb hsc hb_b hc_b hwp3 hwp_w hvp_v hwp_lt_vp hwp_s
                hM2 hMy hndvd hbf_M hcf_M hbf_wp hcf_vp hbf_cf_card hwp_in_b hvp_in_c hb3' hc3' hb_nc' hc_nc' hsp2'
                hb_sum hc_sum (by clear * - hcard; omega) hcases_3 hkb_le hkc_le hkkc hmn_mx heq)

private lemma h3_greedy_extract {Lb0 Lc0 : List ℕ} {wp vp : ℕ}
    (hsb : Lb0.Pairwise (· ≤ ·)) (hsc : Lc0.Pairwise (· ≤ ·))
    (hLb0_ne : Lb0 ≠ []) (hLc0_ne : Lc0 ≠ [])
    (hb_b : ∀ x ∈ Lb0, 2 ≤ x ∧ x ≤ wp) (hc_b : ∀ y ∈ Lc0, 2 ≤ y ∧ y ≤ vp)
    (hM_b : Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ≤ Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne))
    (hnot_dvd : ¬ ∀ x ∈ Lb0, Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ∣ x) :
    let M := Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne)
    ∃ (Lb Lc : List ℕ) (bf cf : Multiset ℕ) (y : ℕ),
      Lb.Pairwise (· ≤ ·) ∧ Lc.Pairwise (· ≤ ·) ∧
      (Lb0 : Multiset ℕ) = bf + (Lb : Multiset ℕ) ∧
      (Lc0 : Multiset ℕ) = cf + (Lc : Multiset ℕ) ∧
      bf.card + cf.card = 2 ∧
      2 ≤ M ∧ M < y ∧ ¬ M ∣ y ∧
      M ∈ bf + cf ∧ y ∈ bf + cf ∧
      (∀ x ∈ bf, M ≤ x) ∧ (∀ z ∈ cf, M ≤ z) ∧
      (∀ x ∈ Lb, M ≤ x ∧ x ≤ wp) ∧ (∀ z ∈ Lc, M ≤ z ∧ z ≤ vp) ∧
      bf = {M, y} ∧ cf = 0 ∧ y ≤ wp := by
  set M := Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne)
  have hM2 : 2 ≤ M := (hb_b _ (List.getElem_mem _)).1
  have hLb0_geM : ∀ x ∈ Lb0, M ≤ x := fun x hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsb (Nat.zero_le i) hi
  have hLc0_geM : ∀ z ∈ Lc0, M ≤ z := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    exact le_trans hM_b (list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi)
  rcases h2_sorted_erase hsb (List.getElem_mem (List.length_pos_of_ne_nil hLb0_ne)) with
    ⟨Lb1, hLb1_s, hLb1_eq, _, _, hLb1_mem⟩
  have hnb : ∃ x ∈ Lb1, ¬ M ∣ x := by
    by_contra hnone; push Not at hnone
    apply hnot_dvd
    intro x hx
    have hxm : x ∈ (Lb0 : Multiset ℕ) := Multiset.mem_coe.mpr hx
    rw [hLb1_eq] at hxm
    rcases Multiset.mem_cons.mp hxm with rfl | hx'
    · exact dvd_refl M
    · exact hnone x (Multiset.mem_coe.mp hx')
  rcases h2_sorted_exists_min_pred hLb1_s hnb with ⟨yb, hyb_m, hyb_nd, _⟩
  rcases h2_sorted_erase hLb1_s hyb_m with ⟨Lb2, hLb2_s, hLb2_eq, _, _, hLb2_mem⟩
  have hyb_gt : M < yb := by
    have hge := hLb0_geM yb (hLb1_mem yb hyb_m)
    by_contra hle; have heq : yb = M := by omega
    exact hyb_nd (heq ▸ dvd_refl M)
  refine ⟨Lb2, Lc0, {M, yb}, 0, yb, hLb2_s, hsc,
    by rw [hLb1_eq, hLb2_eq]; simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]; rfl,
    by simp, by simp, hM2, hyb_gt, hyb_nd,
    by simp, by simp,
    fun x hx => by simp at hx; rcases hx with rfl | rfl; exact le_rfl; omega,
    by simp,
    fun x hx => ⟨hLb0_geM x (hLb1_mem x (hLb2_mem x hx)), (hb_b x (hLb1_mem x (hLb2_mem x hx))).2⟩,
    fun z hz => ⟨hLc0_geM z hz, (hc_b z hz).2⟩,
    rfl, rfl, (hb_b yb (hLb1_mem yb hyb_m)).2⟩

private lemma h2_piece_c2_ordered_h3 {d p q s : ℕ} {b c : Multiset ℕ} {w wp v vp : ℕ} {Lb0 Lc0 : List ℕ}
    (hd9 : 9 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hbs' : b.sum = d) (hcs' : c.sum = d)
    (hbc_c : b.card + c.card = p + q - 2) (hb3' : 3 ≤ b.card) (hc3' : 3 ≤ c.card)
    (hb_nc' : ∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) (hc_nc' : ∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂)
    (hsp2' : (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂))
    (hb_eq : b = w ::ₘ (Lb0 : Multiset ℕ)) (hc_eq : c = v ::ₘ (Lc0 : Multiset ℕ))
    (hsb0 : Lb0.Pairwise (· ≤ ·)) (hsc0 : Lc0.Pairwise (· ≤ ·))
    (hLb0_ne : Lb0 ≠ []) (hLc0_ne : Lc0 ≠ [])
    (hwp3 : 3 ≤ wp) (hwp_w : wp ≤ w) (hvp_v : vp ≤ v) (hwp_le_vp : wp ≤ vp)
    (hLb0_b : ∀ x ∈ Lb0, 2 ≤ x ∧ x ≤ wp) (hLc0_b : ∀ y ∈ Lc0, 2 ≤ y ∧ y ≤ vp)
    (hwp_mem : wp ∈ Lb0) (hvp_mem : vp ∈ Lc0)
    (hwp_lt_vp : wp < vp)
    (hM_b : Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ≤ Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne))
    (hnot_dvd : ¬ ∀ x ∈ Lb0, Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ∣ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwp_s_lt : wp - 3 < s := by
    have hlen0 : Lb0.length + Lc0.length = p + q - 4 := by
      have h1 := congrArg Multiset.card hb_eq; have h2 := congrArg Multiset.card hc_eq
      simp only [Multiset.card_cons, Multiset.coe_card] at h1 h2; clear * - h1 h2 hbc_c hq4 hqp; omega
    have hbs0 : Lb0.sum + w = d := by have h1 := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons, Multiset.sum_coe] at h1; clear * - h1 hbs'; omega
    have hcs0 : Lc0.sum + v = d := by have h1 := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_cons, Multiset.sum_coe] at h1; clear * - h1 hcs'; omega
    have h2b_wp : 2 * Lb0.length + (wp - 2) ≤ Lb0.sum := by
      have h1 := (Multiset.cons_erase (Multiset.mem_coe.mpr hwp_mem)).symm
      have h2 := congrArg Multiset.card h1; have h3 := congrArg Multiset.sum h1
      simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.card_cons, Multiset.sum_cons] at h2 h3
      have h4 := h2_ms_ge_sum (m := (Lb0 : Multiset ℕ).erase wp) (k := 2) (fun x hx =>
        (hLb0_b x (Multiset.mem_coe.mp (h1 ▸ Multiset.mem_cons_of_mem hx))).1)
      clear * - h2 h3 h4 hwp3; omega
    have h2c_vp : 2 * Lc0.length + (vp - 2) ≤ Lc0.sum := by
      have h1 := (Multiset.cons_erase (Multiset.mem_coe.mpr hvp_mem)).symm
      have h2 := congrArg Multiset.card h1; have h3 := congrArg Multiset.sum h1
      simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.card_cons, Multiset.sum_cons] at h2 h3
      have h4 := h2_ms_ge_sum (m := (Lc0 : Multiset ℕ).erase vp) (k := 2) (fun y hy =>
        (hLc0_b y (Multiset.mem_coe.mp (h1 ▸ Multiset.mem_cons_of_mem hy))).1)
      clear * - h2 h3 h4 hwp3 hwp_le_vp; omega
    clear * - hlen0 h2b_wp h2c_vp hbs0 hcs0 hpqs hwp3 hwp_w hvp_v hwp_le_vp hs1; omega
  have hwp_s : wp - 3 ≤ s := le_of_lt hwp_s_lt
  set M0 := Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne)
  rcases h3_greedy_extract hsb0 hsc0 hLb0_ne hLc0_ne hLb0_b hLc0_b hM_b hnot_dvd with
    ⟨Lb, Lc, bf, cf, y, hsb, hsc, hLb0_eq, hLc0_eq, hbf_cf_card, hM2, hMy, hndvd,
      hM_in, hy_in, hbf_M, hcf_M, hb_b, hc_b, hbf_eq, hcf_eq, hy_wp⟩
  have hb_eq' : b = w ::ₘ (bf + (Lb : Multiset ℕ)) := by rw [hb_eq, hLb0_eq]
  have hc_eq' : c = v ::ₘ (cf + (Lc : Multiset ℕ)) := by rw [hc_eq, hLc0_eq]
  have hbf_wp : ∀ x ∈ bf, x ≤ wp := fun x hx =>
    (hLb0_b x (Multiset.mem_coe.mp (hLb0_eq ▸ Multiset.mem_add.mpr (Or.inl hx)))).2
  have hcf_vp : ∀ z ∈ cf, z ≤ vp := fun z hz =>
    (hLc0_b z (Multiset.mem_coe.mp (hLc0_eq ▸ Multiset.mem_add.mpr (Or.inl hz)))).2
  have hwp_in_b : wp ∈ bf + (Lb : Multiset ℕ) := hLb0_eq ▸ Multiset.mem_coe.mpr hwp_mem
  have hvp_in_c : vp ∈ cf + (Lc : Multiset ℕ) := hLc0_eq ▸ Multiset.mem_coe.mpr hvp_mem
  have hb_sum : bf.sum + Lb.sum + w = d := by
    have := congrArg Multiset.sum hb_eq'; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at this; omega
  have hc_sum : cf.sum + Lc.sum + v = d := by
    have := congrArg Multiset.sum hc_eq'; simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at this; omega
  have hcard : Lb.length + Lc.length = p + q - 6 := by
    have h1 := congrArg Multiset.card hb_eq'; have h2 := congrArg Multiset.card hc_eq'
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card] at h1 h2; clear * - h1 h2 hbf_cf_card hbc_c hq4 hqp; omega
  have h2_in_bf_if : 2 ∈ Lb → 2 ∈ bf := fun h2L => by
    have h2_in_Lb0 : 2 ∈ Lb0 := Multiset.mem_coe.mp (hLb0_eq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr h2L)))
    have hLb0_0 : M0 = 2 := by
      rcases List.getElem_of_mem h2_in_Lb0 with ⟨i, hi, hi2⟩
      have h1 := list_getElem_mono_of_pairwise hsb0 (Nat.zero_le i) hi
      have h2 := (hLb0_b _ (List.getElem_mem (List.length_pos_of_ne_nil hLb0_ne))).1
      dsimp only [M0]; omega
    dsimp only [M0] at hLb0_0; rw [hbf_eq, hLb0_0]; simp
  have hLb0_vp : ∀ (h : Lc ≠ []), cf = 0 ∨ cf = {M0} → vp ≤ Lc[Lc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) one_pos) := by
    intro hLc_ne _
    have hvp_in_Lc : vp ∈ Lc := by
      rcases Multiset.mem_add.mp hvp_in_c with h1 | h2
      · rw [hcf_eq] at h1; simp at h1
      · exact Multiset.mem_coe.mp h2
    rcases List.getElem_of_mem hvp_in_Lc with ⟨i, hi, rfl⟩
    exact list_getElem_mono_of_pairwise hsc (by omega : i ≤ Lc.length - 1) (by omega)
  have hbf0_M : bf = 0 → ∀ x ∈ Lb, 2 * M0 ≤ x ∨ y ≤ x := fun h0 => by
    rw [hbf_eq] at h0; simp at h0
  rw [hb_eq'] at hb3' hb_nc' hsp2' ⊢
  rw [hc_eq'] at hc3' hc_nc' hsp2' ⊢
  exact h2_piece_c2_after_extract_h2 hd9 hq4 hqp hs1 hpqs hsb hsc hb_b hc_b
    hwp3 hwp_w hvp_v hwp_lt_vp hwp_s hM2 hMy hndvd hM_in hy_in hbf_M hcf_M hbf_wp hcf_vp
    hbf_cf_card hwp_in_b hvp_in_c hb3' hc3' hb_nc' hc_nc' hsp2' hb_sum hc_sum hcard
    (Or.inl ⟨hbf_eq, hcf_eq, hy_wp⟩) (Or.inl ⟨hbf_eq, hcf_eq, hy_wp⟩) hbf0_M h2_in_bf_if hLb0_vp hcf_eq

private lemma h4_r1_h3_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb_r3 _hc_r3 _hne hb_nc hc_nc hsp2
    w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt _hnot_mdiv _hcv1 hminb _hbw2 hnot_mdvd
  rcases h2_decomp_a ha ha3 hra2 h2a h3a with ⟨p, q, s, hq4, hqp, hs1, hpqs, ha_eq⟩
  have ha_card : a.card = s + 2 := by
    have h := congrArg Multiset.card ha_eq
    simp only [Multiset.card_cons, Multiset.card_replicate] at h; omega
  have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by have := hb.1 x hx; have : x ≠ 1 := fun h => h1b (h ▸ hx); omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by have := hc.1 y hy; have : y ≠ 1 := fun h => h1c (h ▸ hy); omega
  rcases h4_r1_extract_ordered hb2 hc2 hb3 hc3 hb_r3 hw hw_le hwp hwp_le hv hv_le hvp hvp_le with
    ⟨Lb0, Lc0, hb_eq, hc_eq, hLb0_eq, hLc0_eq, hsb0, hsc0, hLb0_ne, hLc0_ne, hwp3, hwp_w, hvp_v, hLb0_b, hLc0_b, hwp_mem, hvp_mem⟩
  have hM_b : Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ≤ Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne) := by
    rcases hminb with ⟨xm, hxm, hxmin⟩
    have h1 : Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ≤ xm := by
      rw [hb_eq] at hxm
      rcases Multiset.mem_cons.mp hxm with rfl | hxm'
      · exact le_trans (hLb0_b _ (List.getElem_mem _)).2 hwp_w
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp hxm') with ⟨i, hi, rfl⟩
        exact list_getElem_mono_of_pairwise hsb0 (Nat.zero_le i) hi
    have h2 : xm ≤ Lc0[0]'(List.length_pos_of_ne_nil hLc0_ne) :=
      hxmin _ (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem _)))
    exact le_trans h1 h2
  have hnot_dvd : ¬ ∀ x ∈ Lb0, Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne) ∣ x := by
    intro hall
    apply hnot_mdvd
    refine ⟨Lb0[0]'(List.length_pos_of_ne_nil hLb0_ne),
      hLb0_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _), ?_, ?_⟩
    · intro x hx
      rw [← hLb0_eq] at hx
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
      exact list_getElem_mono_of_pairwise hsb0 (Nat.zero_le i) hi
    · intro x hx
      rw [← hLb0_eq] at hx
      exact hall x (Multiset.mem_coe.mp hx)
  exact h2_real_cast rfl ha_eq.symm rfl rfl
    (h2_piece_c2_ordered_h3 hd9 hq4 hqp hs1 hpqs hb.2.1 hc.2.1 (by omega) hb3 hc3 hb_nc hc_nc hsp2
      hb_eq hc_eq hsb0 hsc0 hLb0_ne hLc0_ne hwp3 hwp_w hvp_v (le_of_lt hlt) hLb0_b hLc0_b hwp_mem hvp_mem
      hlt hM_b hnot_dvd)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3.h4_r1_h3_main
