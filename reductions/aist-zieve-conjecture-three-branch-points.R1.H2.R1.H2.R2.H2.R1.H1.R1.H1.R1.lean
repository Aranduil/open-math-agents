import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Higher-Genus r3(a) = 0 Unconditional r3 <= 1 Linear-Path Closure & Binary-Terminal Split
-- Credit: @pokemonlover1234
--
-- Lossless 3-way reduction of higher-genus r3(a) = 0 (a = {2^k, 1^s}, h >= 1, min(r) >= 3, both1, not DoubleTree).
-- Closes 100% of r3(b) <= 1 or r3(c) <= 1 unconditionally for all d and all h >= 1 via linear-path z-splitting,
-- E1 1-cycle peeling, and general x-edge subdivision (higher_genus_r31_path).
-- Splits the residual 2 <= r3(b) and 2 <= r3(c) along strictly finite 2-valued invariants (preserving not DoubleTree):
-- H1 (h = 1, 2 in b or 2 in c), H2 (h = 1, 2 notin b and 2 notin c), and H3 (2 <= h).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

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

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

private lemma r31p_fixed_zpow {α : Type*} (p : Perm α) {a : α} (ha : p a = a) (k : ℤ) :
    (p ^ k) a = a := by
  have hinv : p⁻¹ a = a := by
    have h1 : p⁻¹ (p a) = a := perm_inv_apply p a
    rwa [ha] at h1
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply, ha, ih]
  | pred n ih =>
    rw [zpow_sub_one, Perm.mul_apply, hinv, ih]

private lemma r31p_sameCycle_of_fixed {α : Type*} {p : Perm α} {a b : α} (ha : p a = a) :
    p.SameCycle a b ↔ a = b := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (r31p_fixed_zpow p ha k).symm
  · rintro rfl
    exact SameCycle.refl p a

private lemma r31p_sameCycle_conj {α : Type*} (p q : Perm α) (a b : α) :
    (q * p * q⁻¹).SameCycle (q a) (q b) ↔ p.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [conj_zpow] at hk
    simp only [Perm.mul_apply, perm_inv_apply] at hk
    exact q.injective hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [conj_zpow]
    simp only [Perm.mul_apply, perm_inv_apply]

private lemma r31p_oL_conj {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) (a : α) :
    oL (q * p * q⁻¹) (q a) = oL p a := by
  classical
  unfold oL
  have himg : orbSet (q * p * q⁻¹) (q a) = (orbSet p a).image q := by
    ext x
    simp only [mem_orbSet, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨q⁻¹ x, ?_, perm_apply_inv q x⟩
      rw [← r31p_sameCycle_conj p q a (q⁻¹ x), perm_apply_inv]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      exact (r31p_sameCycle_conj p q a y).mpr hy
  rw [himg, Finset.card_image_of_injective _ q.injective]

private lemma r31p_oL_eq_of_period {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) (a : α) (m : ℕ) (hm : 0 < m)
    (hper : (p ^ m) a = a)
    (hinj : ∀ i j : ℕ, i < m → j < m → (p ^ i) a = (p ^ j) a → i = j) :
    oL p a = m ∧ ∀ w : α, p.SameCycle a w ↔ ∃ i : ℕ, i < m ∧ (p ^ i) a = w := by
  classical
  have hchar : ∀ w : α, p.SameCycle a w ↔ ∃ i : ℕ, i < m ∧ (p ^ i) a = w := by
    intro w
    constructor
    · rintro ⟨t, rfl⟩
      have hnat_mul : ∀ q : ℕ, (p ^ (m * q)) a = a := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
      have hnat : ∀ n : ℕ, ∃ i : ℕ, i < m ∧ (p ^ i) a = (p ^ n) a := by
        intro n
        refine ⟨n % m, Nat.mod_lt n hm, ?_⟩
        conv_rhs => rw [← Nat.div_add_mod n m, add_comm, pow_add, Perm.mul_apply, hnat_mul]
      cases t with
      | ofNat n =>
        rcases hnat n with ⟨i, hi, heq⟩
        exact ⟨i, hi, by simpa [zpow_natCast] using heq⟩
      | negSucc n =>
        let k := n + 1
        have hk_le : k ≤ m * k := Nat.le_mul_of_pos_left k hm
        have hpos_eq : (p ^ (Int.negSucc n)) a = (p ^ (m * k - k)) a := by
          have h1 : (p ^ (k : ℤ)) ((p ^ (Int.negSucc n)) a) = a := by
            rw [← Perm.mul_apply, ← zpow_add]
            have hz : (k : ℤ) + Int.negSucc n = 0 := by omega
            rw [hz, zpow_zero]; rfl
          have h2 : (p ^ (k : ℤ)) ((p ^ (m * k - k)) a) = a := by
            rw [zpow_natCast, ← Perm.mul_apply, ← pow_add,
              show k + (m * k - k) = m * k by omega, hnat_mul]
          exact (p ^ (k : ℤ)).injective (h1.trans h2.symm)
        rcases hnat (m * k - k) with ⟨i, hi, heq⟩
        exact ⟨i, hi, heq.trans hpos_eq.symm⟩
    · rintro ⟨i, _, rfl⟩
      exact sameCycle_of_nat_pow rfl
  have horb : orbSet p a = (Finset.range m).image (fun i => (p ^ i) a) := by
    ext w
    simp only [mem_orbSet, Finset.mem_image, Finset.mem_range]
    exact hchar w
  refine ⟨?_, hchar⟩
  unfold oL
  rw [horb, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

private lemma r31p_pow_inj_and_period {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) (a : α) :
    (p ^ oL p a) a = a ∧
    (∀ i j : ℕ, i < oL p a → j < oL p a → (p ^ i) a = (p ^ j) a → i = j) ∧
    (∀ w : α, p.SameCycle a w ↔ ∃ i : ℕ, i < oL p a ∧ (p ^ i) a = w) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) a = a := by
    refine ⟨orderOf p, orderOf_pos p, ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  let m := Nat.find hex
  have hm_spec : 0 < m ∧ (p ^ m) a = a := Nat.find_spec hex
  have hinj : ∀ i j : ℕ, i < m → j < m → (p ^ i) a = (p ^ j) a → i = j := by
    intro i j hi hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hltm : j - i < m := by omega
      have hpos : 0 < j - i := by omega
      have hfix : (p ^ (j - i)) a = a := by
        apply (p ^ i).injective
        rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact hij.symm
      exact Nat.find_min hex hltm ⟨hpos, hfix⟩
    · have hltm : i - j < m := by omega
      have hpos : 0 < i - j := by omega
      have hfix : (p ^ (i - j)) a = a := by
        apply (p ^ j).injective
        rw [← Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact hij
      exact Nat.find_min hex hltm ⟨hpos, hfix⟩
  have hres := r31p_oL_eq_of_period p a m hm_spec.1 hm_spec.2 hinj
  rw [hres.1]
  exact ⟨hm_spec.2, hinj, hres.2⟩

private lemma r31p_fullCycleType_count_zero {d : ℕ} (p : Perm (Fin d)) :
    (fullCycleType p).count 0 = 0 := by
  refine Multiset.count_eq_zero.mpr (fun hmem => ?_)
  simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
  rcases hmem with hct | ⟨_, h1⟩
  · have := two_le_of_mem_cycleType hct
    omega
  · omega

private lemma r31p_fullCycleType_eq_replicate_of_all_oL {d k c : ℕ} {p : Perm (Fin d)}
    (hk : 0 < k) (hd : k * c = d) (hoL : ∀ i : Fin d, oL p i = k) :
    fullCycleType p = Multiset.replicate c k := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    rw [r31p_fullCycleType_count_zero, Multiset.count_replicate]
    split_ifs with h
    · omega
    · rfl
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType, Multiset.count_replicate]
    by_cases hmk : m = k
    · subst hmk
      simp only [ite_true]
      have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = m) = Finset.univ := by
        ext u
        simp [hoL u]
      rw [hfilt, Finset.card_univ, Fintype.card_fin, hd]
    · simp only [Ne.symm hmk, ite_false, mul_zero]
      have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = m) = ∅ := by
        ext u
        simp [hoL u, Ne.symm hmk]
      rw [hfilt, Finset.card_empty]

private lemma r31p_finCongr_props {m n : ℕ} (h : m = n) (x y z : Perm (Fin m)) :
    let e := finCongr h
    let x' := e.permCongr x
    let y' := e.permCongr y
    let z' := e.permCongr z
    (x * y * z = 1 → x' * y' * z' = 1) ∧
    (Transitive x y z → Transitive x' y' z') ∧
    fullCycleType x' = fullCycleType x ∧
    fullCycleType y' = fullCycleType y ∧
    fullCycleType z' = fullCycleType z ∧
    (∀ a : Fin m, x' (e a) = e (x a) ∧ y' (e a) = e (y a) ∧ z' (e a) = e (z a)) ∧
    (∀ a : Fin m, oL x' (e a) = oL x a ∧ oL y' (e a) = oL y a ∧ oL z' (e a) = oL z a) ∧
    (∀ a b : Fin m, (x'.SameCycle (e a) (e b) ↔ x.SameCycle a b) ∧
      (y'.SameCycle (e a) (e b) ↔ y.SameCycle a b) ∧
      (z'.SameCycle (e a) (e b) ↔ z.SameCycle a b)) := by
  subst h
  refine ⟨fun h => h, fun h => h, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

private lemma r31p_fullCycleType_swap_mul_split {d : ℕ} (p : Perm (Fin d)) (u : Fin d)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < oL p u) :
    let v := (p ^ k) u
    let p' := swap u v * p
    ¬ p'.SameCycle u v ∧
    oL p' u = k ∧ oL p' v = oL p u - k ∧
    fullCycleType p' + {oL p u} = fullCycleType p + {k, oL p u - k} ∧
    (∀ i : ℕ, i < k → (p' ^ i) u = (p ^ i) u ∧ p'.SameCycle u ((p ^ i) u)) ∧
    (∀ i : ℕ, i < oL p u - k → (p' ^ i) v = (p ^ (k + i)) u ∧ p'.SameCycle v ((p ^ (k + i)) u)) ∧
    (∀ w : Fin d, ¬ p.SameCycle u w →
      oL p' w = oL p w ∧ ¬ p'.SameCycle u w ∧ ¬ p'.SameCycle v w ∧
      (∀ w' : Fin d, p'.SameCycle w w' ↔ p.SameCycle w w') ∧ p' w = p w) := by
  intro v p'
  obtain ⟨hper, hinj, hchar⟩ := r31p_pow_inj_and_period p u
  have hp'_step : ∀ i : ℕ, i < oL p u →
      p' ((p ^ i) u) =
        if i + 1 = k then u
        else if i + 1 = oL p u then v
        else (p ^ (i + 1)) u := by
    intro i hi
    have hmul : p ((p ^ i) u) = (p ^ (i + 1)) u := by
      rw [pow_succ', Perm.mul_apply]
    change swap u v (p ((p ^ i) u)) = _
    rw [hmul]
    by_cases h1 : i + 1 = k
    · simp only [h1, ite_true]
      exact swap_apply_right u v
    · simp only [h1, ite_false]
      by_cases h2 : i + 1 = oL p u
      · simp only [h2, ite_true, hper]
        exact swap_apply_left u v
      · simp only [h2, ite_false]
        have hlt : i + 1 < oL p u := by omega
        have hneu : (p ^ (i + 1)) u ≠ u := fun heq => by
          have := hinj (i + 1) 0 hlt (by omega) (by simpa using heq)
          omega
        have hnev : (p ^ (i + 1)) u ≠ v := fun heq => by
          have := hinj (i + 1) k hlt hk2 heq
          omega
        exact swap_apply_of_ne_of_ne hneu hnev
  have hu_pow : ∀ i : ℕ, i < k → (p' ^ i) u = (p ^ i) u := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [pow_succ', Perm.mul_apply, ih (by omega), hp'_step i (by omega)]
      have hne1 : i + 1 ≠ k := by omega
      have hne2 : i + 1 ≠ oL p u := by omega
      simp [hne1, hne2]
  have hu_per : (p' ^ k) u = u := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, pow_succ', Perm.mul_apply, hu_pow (k - 1) (by omega), hp'_step (k - 1) (by omega)]
    have h1 : (k - 1) + 1 = k := by omega
    simp [h1]
  have hu_oL_char : oL p' u = k ∧ ∀ w : Fin d, p'.SameCycle u w ↔ ∃ i : ℕ, i < k ∧ (p' ^ i) u = w := by
    refine r31p_oL_eq_of_period p' u k (by omega) hu_per ?_
    intro i j hi hj hij
    rw [hu_pow i hi, hu_pow j hj] at hij
    exact hinj i j (by omega) (by omega) hij
  have hv_pow : ∀ i : ℕ, i < oL p u - k → (p' ^ i) v = (p ^ (k + i)) u := by
    intro i
    induction i with
    | zero => intro _; simp [v]
    | succ i ih =>
      intro hi
      rw [pow_succ', Perm.mul_apply, ih (by omega), hp'_step (k + i) (by omega)]
      have hne1 : k + i + 1 ≠ k := by omega
      have hne2 : k + i + 1 ≠ oL p u := by omega
      simp only [hne1, hne2, ite_false]
      rw [show k + (i + 1) = k + i + 1 by omega]
  have hv_per : (p' ^ (oL p u - k)) v = v := by
    have hsub : oL p u - k = (oL p u - k - 1) + 1 := by omega
    rw [hsub, pow_succ', Perm.mul_apply, hv_pow (oL p u - k - 1) (by omega),
      hp'_step (k + (oL p u - k - 1)) (by omega)]
    have h1 : oL p u ≠ k := by omega
    have h2 : k + (oL p u - k - 1) + 1 = oL p u := by omega
    rw [h2]
    simp [h1]
  have hv_oL_char : oL p' v = oL p u - k ∧
      ∀ w : Fin d, p'.SameCycle v w ↔ ∃ i : ℕ, i < oL p u - k ∧ (p' ^ i) v = w := by
    refine r31p_oL_eq_of_period p' v (oL p u - k) (by omega) hv_per ?_
    intro i j hi hj hij
    rw [hv_pow i hi, hv_pow j hj] at hij
    have := hinj (k + i) (k + j) (by omega) (by omega) hij
    omega
  have hnp' : ¬ p'.SameCycle u v := by
    intro hsc
    rcases (hu_oL_char.2 v).mp hsc with ⟨i, hi, heq⟩
    rw [hu_pow i hi] at heq
    have := hinj i k (by omega) hk2 heq
    omega
  have hback : swap u v * p' = p := by
    simp only [p', ← mul_assoc, swap_mul_self, one_mul]
  have hfct : fullCycleType p' + {oL p u} = fullCycleType p + {k, oL p u - k} := by
    have h := fullCycleType_swap_mul p' hnp'
    rw [hback, hu_oL_char.1, hv_oL_char.1, show k + (oL p u - k) = oL p u by omega] at h
    exact h.symm
  refine ⟨hnp', hu_oL_char.1, hv_oL_char.1, hfct, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨hu_pow i hi, (hu_oL_char.2 _).mpr ⟨i, hi, hu_pow i hi⟩⟩
  · intro i hi
    exact ⟨hv_pow i hi, (hv_oL_char.2 _).mpr ⟨i, hi, hv_pow i hi⟩⟩
  · intro w hw
    have hnu : ¬ p'.SameCycle u w := by
      intro hsc
      rcases (hu_oL_char.2 w).mp hsc with ⟨i, hi, rfl⟩
      rw [hu_pow i hi] at hw
      exact hw (sameCycle_of_nat_pow rfl)
    have hnv : ¬ p'.SameCycle v w := by
      intro hsc
      rcases (hv_oL_char.2 w).mp hsc with ⟨i, hi, rfl⟩
      rw [hv_pow i hi] at hw
      exact hw (sameCycle_of_nat_pow rfl)
    have hoL_eq : oL p' w = oL p w := by
      have h := oL_swap_mul_other p' hnu hnv
      rw [hback] at h
      exact h.symm
    have hsc_iff : ∀ w' : Fin d, p'.SameCycle w w' ↔ p.SameCycle w w' := by
      intro w'
      have h := sameCycle_swap_mul_other p' (x := w) (y := w') hnu hnv
      rw [hback] at h
      exact h.symm
    have hpw : p' w = p w := by
      have hne1 : p w ≠ u := by
        intro heq
        apply hw
        refine ⟨-1, ?_⟩
        rw [zpow_neg_one]
        exact (Perm.inv_eq_iff_eq).mpr heq.symm
      have hne2 : p w ≠ v := by
        intro heq
        apply hw
        have huv : p.SameCycle u v := sameCycle_of_nat_pow rfl
        have hvw : p.SameCycle v w := by
          refine ⟨-1, ?_⟩
          rw [zpow_neg_one]
          exact (Perm.inv_eq_iff_eq).mpr heq.symm
        exact huv.trans hvw
      exact swap_apply_of_ne_of_ne hne1 hne2
    exact ⟨hoL_eq, hnu, hnv, hsc_iff, hpw⟩

-- ============================================================================
-- Section 2: Direct-Sum Gluing Merging y and z (Keeping x Untouched)
-- ============================================================================

private lemma r31p_permSum_glue_yz {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let x' := permSum x₁ x₂
    let y' := permSum y₁ y₂ * swap i₁ i₂
    let z' := swap i₁ i₂ * permSum z₁ z₂
    x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  intro i₁ i₂ x' y' z'
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by
            simp only [x', y', z']; group
      _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  refine ⟨hxyz', ?_⟩
  rw [transitive_iff_xy hxyz']
  set G := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'_mem : x' ∈ G := Subgroup.subset_closure (by simp)
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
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
    have h1 := (transitive_iff_xy hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs1 | hs2
      · rw [hs1]; exact ⟨x', hx'_mem, permSum_inl x₁ x₂ a⟩
      · rw [hs2]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul g1 g2 _ _ ih1 ih2 =>
      rcases ih2 a with ⟨k2, hk2, heq2⟩
      rcases ih1 (g2 a) with ⟨k1, hk1, heq1⟩
      exact ⟨k1 * k2, Subgroup.mul_mem G hk1 hk2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv g _ ih =>
      rcases ih (g⁻¹ a) with ⟨k, hk, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨k⁻¹, Subgroup.inv_mem G hk, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_xy hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs1 | hs2
      · rw [hs1]; exact ⟨x', hx'_mem, permSum_inr x₁ x₂ a⟩
      · rw [hs2]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul g1 g2 _ _ ih1 ih2 =>
      rcases ih2 a with ⟨k2, hk2, heq2⟩
      rcases ih1 (g2 a) with ⟨k1, hk1, heq1⟩
      exact ⟨k1 * k2, Subgroup.mul_mem G hk1 hk2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv g _ ih =>
      rcases ih (g⁻¹ a) with ⟨k, hk, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨k⁻¹, Subgroup.inv_mem G hk, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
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
        rw [Perm.mul_apply, Perm.mul_apply, heq1,
          show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl, heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1,
        by rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

-- ============================================================================
-- Section 3: Concrete Fin 2 Permutations and Iterated E1 Gluing
-- ============================================================================

private lemma r31p_oL_swap_fin2 (i : Fin 2) : oL (swap (0 : Fin 2) 1) i = 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hper : ((swap (0 : Fin 2) 1) ^ 2) i = i := by
    rw [pow_two, swap_mul_self]
    rfl
  have hne : swap (0 : Fin 2) 1 i ≠ i := by
    fin_cases i
    · simp [h01.symm]
    · simp [h01]
  have h := r31p_oL_eq_of_period (swap (0 : Fin 2) 1) i 2 (by omega) hper (by
    intro a b ha hb hab
    rcases a with _ | _ | a <;> rcases b with _ | _ | b
    · rfl
    · exact absurd hab.symm hne
    · omega
    · exact absurd hab hne
    · rfl
    · omega
    · omega
    · omega
    · omega)
  exact h.1

private lemma r31p_fullCycleType_swap_fin2 : fullCycleType (swap (0 : Fin 2) 1) = {2} := by
  simpa using r31p_fullCycleType_eq_replicate_of_all_oL (d := 2) (k := 2) (c := 1)
    (p := swap (0 : Fin 2) 1) (by omega) (by omega) r31p_oL_swap_fin2

private lemma r31p_fullCycleType_one_fin2 : fullCycleType (1 : Perm (Fin 2)) = {1, 1} := by
  have hoL : ∀ i : Fin 2, oL (1 : Perm (Fin 2)) i = 1 := fun i =>
    (oL_eq_one_iff (1 : Perm (Fin 2)) i).mpr rfl
  have h := r31p_fullCycleType_eq_replicate_of_all_oL (d := 2) (k := 1) (c := 2)
    (p := (1 : Perm (Fin 2))) (by omega) (by omega) hoL
  simpa [Multiset.replicate_succ] using h

private lemma r31p_glue_E1_step {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (p : Fin d) :
    ∃ (x' y' z' : Perm (Fin (d + 2))) (ι : Fin d ↪ Fin (d + 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + {2} ∧
      fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + 1} + {1} ∧
      fullCycleType z' + {oL z p} = fullCycleType z + {oL z p + 2} ∧
      oL y' (ι p) = oL y p + 1 ∧ oL z' (ι p) = oL z p + 2 ∧
      (∀ v : Fin d, x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, y.SameCycle p v → y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + 1) ∧
      (∀ v : Fin d, ¬ y.SameCycle p v → ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v) ∧
      (∀ v : Fin d, z.SameCycle p v → z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z p + 2) ∧
      (∀ v : Fin d, ¬ z.SameCycle p v → ¬ z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z v ∧
        (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w) ∧ z' (ι v) = ι (z v)) := by
  let x₂ : Perm (Fin 2) := swap 0 1
  let y₂ : Perm (Fin 2) := 1
  let z₂ : Perm (Fin 2) := swap 0 1
  have hxyz₂ : x₂ * y₂ * z₂ = 1 := by simp [x₂, y₂, z₂]
  have htr₂ : Transitive x₂ y₂ z₂ := by
    rw [transitive_iff_yz hxyz₂]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨z₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨z₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  let ι : Fin d ↪ Fin (d + 2) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let i₁ : Fin (d + 2) := ι p
  let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr (0 : Fin 2))
  let x' := permSum x x₂
  let y' := permSum y y₂ * swap i₁ i₂
  let z' := swap i₁ i₂ * permSum z z₂
  have hglue := r31p_permSum_glue_yz hxyz hxyz₂ htr htr₂ p 0
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ p 0
  have hnz : ¬ (permSum z z₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr z z₂ p 0
  have hoL_y1 : ∀ v : Fin d, oL (permSum y y₂) (ι v) = oL y v := fun v => permSum_oL_inl y y₂ v
  have hoL_z1 : ∀ v : Fin d, oL (permSum z z₂) (ι v) = oL z v := fun v => permSum_oL_inl z z₂ v
  have hoL_y2 : oL (permSum y y₂) i₂ = 1 := by
    rw [show i₂ = finSumFinEquiv (Sum.inr (0 : Fin 2)) from rfl, permSum_oL_inr,
      (oL_eq_one_iff y₂ 0).mpr rfl]
  have hoL_z2 : oL (permSum z z₂) i₂ = 2 := by
    rw [show i₂ = finSumFinEquiv (Sum.inr (0 : Fin 2)) from rfl, permSum_oL_inr, r31p_oL_swap_fin2]
  have hfx : fullCycleType x' = fullCycleType x + {2} := by
    rw [permSum_fullCycleType, r31p_fullCycleType_swap_fin2]
  have hfy : fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + 1} + {1} := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, r31p_fullCycleType_one_fin2,
      show i₁ = ι p from rfl, hoL_y1 p, hoL_y2] at h
    have hp1 : ({oL y p, 1} : Multiset ℕ) = {oL y p} + {1} := rfl
    have hp2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp1, hp2] at h
    have h1 : (fullCycleType y' + {oL y p}) + {1} = (fullCycleType y + {oL y p + 1} + {1}) + {1} := by
      calc (fullCycleType y' + {oL y p}) + {1}
          = fullCycleType y' + ({oL y p} + {1}) := by ac_rfl
        _ = fullCycleType y + ({1} + {1}) + {oL y p + 1} := h
        _ = (fullCycleType y + {oL y p + 1} + {1}) + {1} := by ac_rfl
    exact add_right_cancel h1
  have hfz : fullCycleType z' + {oL z p} = fullCycleType z + {oL z p + 2} := by
    have h := fullCycleType_swap_mul (permSum z z₂) hnz
    rw [permSum_fullCycleType, r31p_fullCycleType_swap_fin2,
      show i₁ = ι p from rfl, hoL_z1 p, hoL_z2] at h
    have hp1 : ({oL z p, 2} : Multiset ℕ) = {oL z p} + {2} := rfl
    rw [hp1] at h
    have h1 : (fullCycleType z' + {oL z p}) + {2} = (fullCycleType z + {oL z p + 2}) + {2} := by
      calc (fullCycleType z' + {oL z p}) + {2}
          = fullCycleType z' + ({oL z p} + {2}) := by ac_rfl
        _ = fullCycleType z + {2} + {oL z p + 2} := h
        _ = (fullCycleType z + {oL z p + 2}) + {2} := by ac_rfl
    exact add_right_cancel h1
  have hoLy' : oL y' i₁ = oL y p + 1 := by
    rw [oL_mul_swap_left (permSum y y₂) hny, show i₁ = ι p from rfl, hoL_y1 p, hoL_y2]
  have hoLz' : oL z' i₁ = oL z p + 2 := by
    rw [oL_swap_mul_left (permSum z z₂) hnz, show i₁ = ι p from rfl, hoL_z1 p, hoL_z2]
  refine ⟨x', y', z', ι, hglue.1, hglue.2, hfx, hfy, hfz, hoLy', hoLz', ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨permSum_inl x x₂ v, permSum_oL_inl x x₂ v, fun w => permSum_sameCycle_inl x x₂ v w⟩
  · intro v hv
    have h1 : (permSum y y₂).SameCycle i₁ (ι v) := (permSum_sameCycle_inl y y₂ p v).mpr hv
    have hsc : y'.SameCycle i₁ (ι v) := (sameCycle_mul_swap (permSum y y₂) hny (ι v)).mpr (Or.inl h1)
    exact ⟨hsc, by rw [← oL_of_sameCycle hsc, hoLy']⟩
  · intro v hv
    have h1 : ¬ (permSum y y₂).SameCycle i₁ (ι v) := fun h => hv ((permSum_sameCycle_inl y y₂ p v).mp h)
    have h2 : ¬ (permSum y y₂).SameCycle i₂ (ι v) := fun h => permSum_not_sameCycle_lr y y₂ v 0 h.symm
    refine ⟨?_, by rw [oL_mul_swap_other (permSum y y₂) h1 h2, hoL_y1 v]⟩
    intro hsc
    rcases (sameCycle_mul_swap (permSum y y₂) hny (ι v)).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro v hv
    have h1 : (permSum z z₂).SameCycle i₁ (ι v) := (permSum_sameCycle_inl z z₂ p v).mpr hv
    have hsc : z'.SameCycle i₁ (ι v) := (sameCycle_swap_mul (permSum z z₂) hnz (ι v)).mpr (Or.inl h1)
    exact ⟨hsc, by rw [← oL_of_sameCycle hsc, hoLz']⟩
  · intro v hv
    have h1 : ¬ (permSum z z₂).SameCycle i₁ (ι v) := fun h => hv ((permSum_sameCycle_inl z z₂ p v).mp h)
    have h2 : ¬ (permSum z z₂).SameCycle i₂ (ι v) := fun h => permSum_not_sameCycle_lr z z₂ v 0 h.symm
    have hnsc : ¬ z'.SameCycle i₁ (ι v) := by
      intro hsc
      rcases (sameCycle_swap_mul (permSum z z₂) hnz (ι v)).mp hsc with ha | hb
      · exact h1 ha
      · exact h2 hb
    have hne1 : ι (z v) ≠ i₁ := by
      intro heq
      have hzv : z v = p := ι.injective heq
      apply hv
      refine ⟨-1, ?_⟩
      rw [zpow_neg_one]
      exact (Perm.inv_eq_iff_eq).mpr hzv.symm
    have hne2 : ι (z v) ≠ i₂ := fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq)
    have hz_eq : z' (ι v) = ι (z v) := by
      change swap i₁ i₂ (permSum z z₂ (finSumFinEquiv (Sum.inl v))) = ι (z v)
      rw [permSum_inl, show finSumFinEquiv (Sum.inl (z v)) = ι (z v) from rfl,
        swap_apply_of_ne_of_ne hne1 hne2]
    refine ⟨hnsc, by rw [oL_swap_mul_other (permSum z z₂) h1 h2, hoL_z1 v],
      fun w => by
        rw [sameCycle_swap_mul_other (permSum z z₂) h1 h2]
        exact permSum_sameCycle_inl z z₂ v w, hz_eq⟩

private lemma r31p_glue_E1_iter_aux {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (p : Fin d) (m : ℕ) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * m))) (ι : Fin d ↪ Fin (d + 2 * m)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate m 2 ∧
      fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + m} + Multiset.replicate m 1 ∧
      fullCycleType z' + {oL z p} = fullCycleType z + {oL z p + 2 * m} ∧
      oL y' (ι p) = oL y p + m ∧ oL z' (ι p) = oL z p + 2 * m ∧
      (∀ v : Fin d, x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, y.SameCycle p v → y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + m) ∧
      (∀ v : Fin d, ¬ y.SameCycle p v → ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v) ∧
      (∀ v : Fin d, z.SameCycle p v → z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z p + 2 * m) ∧
      (∀ v : Fin d, ¬ z.SameCycle p v → ¬ z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z v ∧
        (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w) ∧ z' (ι v) = ι (z v)) := by
  induction m with
  | zero =>
    refine ⟨x, y, z, Function.Embedding.refl _, hxyz, htr, by simp, by simp, by simp,
      by simp, by simp, fun v => ⟨rfl, rfl, fun _ => Iff.rfl⟩,
      fun v hv => ⟨hv, by simp [oL_of_sameCycle hv]⟩,
      fun v hv => ⟨hv, rfl⟩,
      fun v hv => ⟨hv, by simp [oL_of_sameCycle hv]⟩,
      fun v hv => ⟨hv, rfl, fun _ => Iff.rfl, rfl⟩⟩
  | succ m ih =>
    rcases ih with ⟨x1, y1, z1, ι1, hxyz1, htr1, hfx1, hfy1, hfz1, hoLy1, hoLz1,
      hx1, hy1_s, hy1_n, hz1_s, hz1_n⟩
    rcases r31p_glue_E1_step hxyz1 htr1 (ι1 p) with
      ⟨x2, y2, z2, ι2, hxyz2, htr2, hfx2, hfy2, hfz2, hoLy2, hoLz2,
        hx2, hy2_s, hy2_n, hz2_s, hz2_n⟩
    have hdim : (d + 2 * m) + 2 = d + 2 * (m + 1) := by omega
    let e := finCongr hdim
    have hcast := r31p_finCongr_props hdim x2 y2 z2
    rcases hcast with ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
    let x' := e.permCongr x2
    let y' := e.permCongr y2
    let z' := e.permCongr z2
    let ι : Fin d ↪ Fin (d + 2 * (m + 1)) := (ι1.trans ι2).trans e.toEmbedding
    have hfx' : fullCycleType x' = fullCycleType x + Multiset.replicate (m + 1) 2 := by
      rw [hc_fx, hfx2, hfx1, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfy' : fullCycleType y' + {oL y p} =
        fullCycleType y + {oL y p + (m + 1)} + Multiset.replicate (m + 1) 1 := by
      rw [hc_fy]
      rw [hoLy1] at hfy2
      have hsum : (fullCycleType y2 + {oL y p}) + {oL y p + m} =
          (fullCycleType y + {oL y p + (m + 1)} + Multiset.replicate (m + 1) 1) + {oL y p + m} := by
        calc (fullCycleType y2 + {oL y p}) + {oL y p + m}
            = (fullCycleType y2 + {oL y p + m}) + {oL y p} := by ac_rfl
          _ = (fullCycleType y1 + {oL y p + m + 1} + {1}) + {oL y p} := by rw [hfy2]
          _ = (fullCycleType y1 + {oL y p}) + {oL y p + m + 1} + {1} := by ac_rfl
          _ = (fullCycleType y + {oL y p + m} + Multiset.replicate m 1) + {oL y p + m + 1} + {1} := by
                rw [hfy1]
          _ = (fullCycleType y + {oL y p + (m + 1)} + Multiset.replicate (m + 1) 1) + {oL y p + m} := by
                rw [Multiset.replicate_succ, ← multiset_add_singleton,
                  show oL y p + (m + 1) = oL y p + m + 1 by omega]
                ac_rfl
      exact add_right_cancel hsum
    have hfz' : fullCycleType z' + {oL z p} = fullCycleType z + {oL z p + 2 * (m + 1)} := by
      rw [hc_fz]
      rw [hoLz1] at hfz2
      have hsum : (fullCycleType z2 + {oL z p}) + {oL z p + 2 * m} =
          (fullCycleType z + {oL z p + 2 * (m + 1)}) + {oL z p + 2 * m} := by
        calc (fullCycleType z2 + {oL z p}) + {oL z p + 2 * m}
            = (fullCycleType z2 + {oL z p + 2 * m}) + {oL z p} := by ac_rfl
          _ = (fullCycleType z1 + {oL z p + 2 * m + 2}) + {oL z p} := by rw [hfz2]
          _ = (fullCycleType z1 + {oL z p}) + {oL z p + 2 * m + 2} := by ac_rfl
          _ = (fullCycleType z + {oL z p + 2 * m}) + {oL z p + 2 * m + 2} := by rw [hfz1]
          _ = (fullCycleType z + {oL z p + 2 * (m + 1)}) + {oL z p + 2 * m} := by
                rw [show oL z p + 2 * (m + 1) = oL z p + 2 * m + 2 by omega]; ac_rfl
      exact add_right_cancel hsum
    refine ⟨x', y', z', ι, hc_xyz hxyz2, hc_tr htr2, hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change oL y' (e (ι2 (ι1 p))) = _
      rw [(hc_oL _).2.1, hoLy2, hoLy1]; omega
    · change oL z' (e (ι2 (ι1 p))) = _
      rw [(hc_oL _).2.2, hoLz2, hoLz1]; omega
    · intro v
      refine ⟨?_, ?_, fun w => ?_⟩
      · change x' (e (ι2 (ι1 v))) = e (ι2 (ι1 (x v)))
        rw [(hc_app _).1, (hx2 (ι1 v)).1, (hx1 v).1]
      · change oL x' (e (ι2 (ι1 v))) = oL x v
        rw [(hc_oL _).1, (hx2 (ι1 v)).2.1, (hx1 v).2.1]
      · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).1, (hx2 (ι1 v)).2.2 (ι1 w), (hx1 v).2.2 w]
    · intro v hv
      have h1 := hy1_s v hv
      have h2 := hy2_s (ι1 v) h1.1
      refine ⟨?_, ?_⟩
      · change y'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)))
        exact (hc_sc _ _).2.1.mpr h2.1
      · change oL y' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.1, h2.2, hoLy1]; omega
    · intro v hv
      have h1 := hy1_n v hv
      have h2 := hy2_n (ι1 v) h1.1
      refine ⟨?_, ?_⟩
      · change ¬ y'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)))
        rw [(hc_sc _ _).2.1]; exact h2.1
      · change oL y' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.1, h2.2, h1.2]
    · intro v hv
      have h1 := hz1_s v hv
      have h2 := hz2_s (ι1 v) h1.1
      refine ⟨?_, ?_⟩
      · change z'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)))
        exact (hc_sc _ _).2.2.mpr h2.1
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2, hoLz1]; omega
    · intro v hv
      have h1 := hz1_n v hv
      have h2 := hz2_n (ι1 v) h1.1
      refine ⟨?_, ?_, fun w => ?_, ?_⟩
      · change ¬ z'.SameCycle (e (ι2 (ι1 p))) (e (ι2 (ι1 v)))
        rw [(hc_sc _ _).2.2]; exact h2.1
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2.1, h1.2.1]
      · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).2.2, h2.2.2.1 (ι1 w), h1.2.2.1 w]
      · change z' (e (ι2 (ι1 v))) = e (ι2 (ι1 (z v)))
        rw [(hc_app _).2.2, h2.2.2.2, h1.2.2.2]

private lemma r31p_glue_E1_iter {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (p : Fin d) (m : ℕ) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * m))) (ι : Fin d ↪ Fin (d + 2 * m)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate m 2 ∧
      fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + m} + Multiset.replicate m 1 ∧
      fullCycleType z' + {oL z p} = fullCycleType z + {oL z p + 2 * m} ∧
      oL y' (ι p) = oL y p + m ∧ oL z' (ι p) = oL z p + 2 * m ∧
      (∀ v : Fin d, x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, y.SameCycle p v → y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + m) ∧
      (∀ v : Fin d, ¬ y.SameCycle p v → ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v) ∧
      (∀ v : Fin d, z.SameCycle p v → z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z p + 2 * m) ∧
      (∀ v : Fin d, ¬ z.SameCycle p v → ¬ z'.SameCycle (ι p) (ι v) ∧ oL z' (ι v) = oL z v ∧
        (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) := by
  rcases r31p_glue_E1_iter_aux hxyz htr p m with
    ⟨x', y', z', ι, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨x', y', z', ι, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun v hv => ⟨(h12 v hv).1, (h12 v hv).2.1, (h12 v hv).2.2.1⟩⟩

-- ============================================================================
-- Section 4: Insert x-2-cycle and Split z-cycle
-- ============================================================================

private lemma r31p_insert_x2_split_z_le {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (p : Fin d) (c_new : ℕ) (hc1 : 1 ≤ c_new) (hc2 : c_new ≤ oL z p)
    (hy_same : y.SameCycle p ((z ^ (c_new - 1)) p)) :
    ∃ (x' y' z' : Perm (Fin (d + 2))) (ι : Fin d ↪ Fin (d + 2)) (a b : Fin (d + 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      a ≠ b ∧ x' a = b ∧ x' b = a ∧
      fullCycleType x' = fullCycleType x + {2} ∧
      fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + 2} ∧
      fullCycleType z' + {oL z p} = fullCycleType z + {c_new, oL z p + 2 - c_new} ∧
      ¬ z'.SameCycle a b ∧ oL z' a = c_new ∧ oL z' b = oL z p + 2 - c_new ∧
      y'.SameCycle (ι p) a ∧ y'.SameCycle (ι p) b ∧ oL y' a = oL y p + 2 ∧ oL y' b = oL y p + 2 ∧
      (∀ i : ℕ, i < c_new - 1 → z'.SameCycle a (ι ((z ^ i) p))) ∧
      (∀ i : ℕ, c_new - 1 ≤ i → i < oL z p → z'.SameCycle b (ι ((z ^ i) p))) ∧
      (∀ v : Fin d, x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, y.SameCycle p v → y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + 2) ∧
      (∀ v : Fin d, ¬ y.SameCycle p v → ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v) ∧
      (∀ v : Fin d, ¬ z.SameCycle p v → ¬ z'.SameCycle a (ι v) ∧ ¬ z'.SameCycle b (ι v) ∧
        oL z' (ι v) = oL z v ∧ (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) ∧
      (∀ w : Fin (d + 2), w = a ∨ w = b ∨ ∃ v : Fin d, ι v = w) ∧
      (∀ v : Fin d, ι v ≠ a ∧ ι v ≠ b) ∧
      (c_new = 1 → ∀ v : Fin d, z v ≠ p → z' (ι v) = ι (z v)) := by
  let ι : Fin d ↪ Fin (d + 2) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let a : Fin (d + 2) := finSumFinEquiv (Sum.inr (0 : Fin 2))
  let b : Fin (d + 2) := finSumFinEquiv (Sum.inr (1 : Fin 2))
  let q := (z ^ (c_new - 1)) p
  let x' := permSum x (swap (0 : Fin 2) 1)
  let y₀ := permSum y (1 : Perm (Fin 2))
  let y₁ := y₀ * swap (ι p) b
  let y' := y₁ * swap (ι q) a
  let z₀ := permSum z (swap (0 : Fin 2) 1)
  let z₁ := swap (ι p) b * z₀
  let z' := swap (ι q) a * z₁
  have hab : a ≠ b := fun h => by
    have : (0 : Fin 2) = 1 := Sum.inr.inj (finSumFinEquiv.injective h)
    exact absurd this (by decide)
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = permSum x (swap 0 1) * y₀ * swap (ι p) b * (swap (ι q) a * swap (ι q) a) *
            swap (ι p) b * z₀ := by simp only [x', y', y₁, z', z₁]; group
      _ = permSum x (swap 0 1) * y₀ * (swap (ι p) b * swap (ι p) b) * z₀ := by
            rw [swap_mul_self, mul_one]; group
      _ = permSum x (swap 0 1) * y₀ * z₀ := by rw [swap_mul_self, mul_one]
      _ = permSum (x * y * z) (swap 0 1 * 1 * swap 0 1) := by
            simp only [y₀, z₀, permSum_mul]
      _ = 1 := by rw [hxyz, mul_one, swap_mul_self, permSum_one]
  have hxa : x' a = b := by
    change permSum x (swap 0 1) (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 1)
    rw [permSum_inr]; rfl
  have hxb : x' b = a := by
    change permSum x (swap 0 1) (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 0)
    rw [permSum_inr]; rfl
  have hfx : fullCycleType x' = fullCycleType x + {2} := by
    rw [permSum_fullCycleType, r31p_fullCycleType_swap_fin2]
  -- Analysis of y'
  have hoLy0_inl : ∀ v : Fin d, oL y₀ (ι v) = oL y v := fun v => permSum_oL_inl y 1 v
  have hsc_y0_inl : ∀ v w : Fin d, y₀.SameCycle (ι v) (ι w) ↔ y.SameCycle v w :=
    fun v w => permSum_sameCycle_inl y 1 v w
  have hny0_pb : ¬ y₀.SameCycle (ι p) b := permSum_not_sameCycle_lr y 1 p 1
  have hoLy0_b : oL y₀ b = 1 := by
    rw [show y₀ = permSum y 1 from rfl, show b = finSumFinEquiv (Sum.inr (1 : Fin 2)) from rfl,
      permSum_oL_inr, (oL_eq_one_iff (1 : Perm (Fin 2)) 1).mpr rfl]
  have hoLy0_a : oL y₀ a = 1 := by
    rw [show y₀ = permSum y 1 from rfl, show a = finSumFinEquiv (Sum.inr (0 : Fin 2)) from rfl,
      permSum_oL_inr, (oL_eq_one_iff (1 : Perm (Fin 2)) 0).mpr rfl]
  have hfy1 : fullCycleType y₁ + {oL y p} = fullCycleType y + {oL y p + 1} + {1} := by
    have h := fullCycleType_mul_swap y₀ hny0_pb
    rw [show y₀ = permSum y 1 from rfl] at h
    rw [permSum_fullCycleType, r31p_fullCycleType_one_fin2] at h
    rw [show oL (permSum y 1) (ι p) = oL y p from hoLy0_inl p,
      show oL (permSum y 1) b = 1 from hoLy0_b] at h
    have hp1 : ({oL y p, 1} : Multiset ℕ) = {oL y p} + {1} := rfl
    have hp2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp1, hp2] at h
    have h1 : (fullCycleType y₁ + {oL y p}) + {1} = (fullCycleType y + {oL y p + 1} + {1}) + {1} := by
      calc (fullCycleType y₁ + {oL y p}) + {1}
          = fullCycleType y₁ + ({oL y p} + {1}) := by ac_rfl
        _ = fullCycleType y + ({1} + {1}) + {oL y p + 1} := h
        _ = (fullCycleType y + {oL y p + 1} + {1}) + {1} := by ac_rfl
    exact add_right_cancel h1
  have hy1_pq : y₁.SameCycle (ι p) (ι q) :=
    (sameCycle_mul_swap y₀ hny0_pb (ι q)).mpr (Or.inl ((hsc_y0_inl p q).mpr hy_same))
  have hy1_pb : y₁.SameCycle (ι p) b :=
    (sameCycle_mul_swap y₀ hny0_pb b).mpr (Or.inr (SameCycle.refl _ b))
  have hoLy1_p : oL y₁ (ι p) = oL y p + 1 := by
    rw [oL_mul_swap_left y₀ hny0_pb, hoLy0_inl p, hoLy0_b]
  have hoLy1_q : oL y₁ (ι q) = oL y p + 1 := by
    rw [← oL_of_sameCycle hy1_pq, hoLy1_p]
  have hny0_pa : ¬ y₀.SameCycle (ι p) a := permSum_not_sameCycle_lr y 1 p 0
  have hny0_ba : ¬ y₀.SameCycle b a := by
    intro h
    have h1 : (1 : Perm (Fin 2)).SameCycle 1 0 := (permSum_sameCycle_inr y 1 1 0).mp h
    have h2 : (1 : Fin 2) = 0 := (r31p_sameCycle_of_fixed rfl).mp h1
    exact absurd h2 (by decide)
  have hny1_pa : ¬ y₁.SameCycle (ι p) a := by
    intro h
    rcases (sameCycle_mul_swap y₀ hny0_pb a).mp h with h1 | h2
    · exact hny0_pa h1
    · exact hny0_ba h2
  have hny1_qa : ¬ y₁.SameCycle (ι q) a := fun h => hny1_pa (hy1_pq.trans h)
  have hoLy1_a : oL y₁ a = 1 := by
    rw [oL_mul_swap_other y₀ hny0_pa hny0_ba, hoLy0_a]
  have hfy' : fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + 2} := by
    have h := fullCycleType_mul_swap y₁ hny1_qa
    rw [hoLy1_q, hoLy1_a] at h
    have hp1 : ({oL y p + 1, 1} : Multiset ℕ) = {oL y p + 1} + {1} := rfl
    rw [hp1] at h
    have hsum : (fullCycleType y' + {oL y p}) + ({oL y p + 1} + {1}) =
        (fullCycleType y + {oL y p + 2}) + ({oL y p + 1} + {1}) := by
      calc (fullCycleType y' + {oL y p}) + ({oL y p + 1} + {1})
          = (fullCycleType y' + ({oL y p + 1} + {1})) + {oL y p} := by ac_rfl
        _ = (fullCycleType y₁ + {oL y p + 1 + 1}) + {oL y p} := by rw [h]
        _ = (fullCycleType y₁ + {oL y p}) + {oL y p + 2} := by
              rw [show oL y p + 1 + 1 = oL y p + 2 by omega]; ac_rfl
        _ = (fullCycleType y + {oL y p + 1} + {1}) + {oL y p + 2} := by rw [hfy1]
        _ = (fullCycleType y + {oL y p + 2}) + ({oL y p + 1} + {1}) := by ac_rfl
    exact add_right_cancel hsum
  have hy'_qp : y'.SameCycle (ι q) (ι p) :=
    (sameCycle_mul_swap y₁ hny1_qa (ι p)).mpr (Or.inl hy1_pq.symm)
  have hy'_qa : y'.SameCycle (ι q) a :=
    (sameCycle_mul_swap y₁ hny1_qa a).mpr (Or.inr (SameCycle.refl _ a))
  have hy'_qb : y'.SameCycle (ι q) b :=
    (sameCycle_mul_swap y₁ hny1_qa b).mpr (Or.inl (hy1_pq.symm.trans hy1_pb))
  have hy'_pa : y'.SameCycle (ι p) a := hy'_qp.symm.trans hy'_qa
  have hy'_pb : y'.SameCycle (ι p) b := hy'_qp.symm.trans hy'_qb
  have hoLy'_q : oL y' (ι q) = oL y p + 2 := by
    rw [oL_mul_swap_left y₁ hny1_qa, hoLy1_q, hoLy1_a]
  have hoLy'_a : oL y' a = oL y p + 2 := by rw [← oL_of_sameCycle hy'_qa, hoLy'_q]
  have hoLy'_b : oL y' b = oL y p + 2 := by rw [← oL_of_sameCycle hy'_qb, hoLy'_q]
  have hy'_pres : ∀ v : Fin d, y.SameCycle p v →
      y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + 2 := by
    intro v hv
    have h1 : y₁.SameCycle (ι p) (ι v) :=
      (sameCycle_mul_swap y₀ hny0_pb (ι v)).mpr (Or.inl ((permSum_sameCycle_inl y 1 p v).mpr hv))
    have h2 : y'.SameCycle (ι q) (ι v) :=
      (sameCycle_mul_swap y₁ hny1_qa (ι v)).mpr (Or.inl (hy1_pq.symm.trans h1))
    exact ⟨hy'_qp.symm.trans h2, by rw [← oL_of_sameCycle h2, hoLy'_q]⟩
  have hy'_other : ∀ v : Fin d, ¬ y.SameCycle p v →
      ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v ∧
      (∀ w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w) := by
    intro v hv
    have h0p : ¬ y₀.SameCycle (ι p) (ι v) := fun h => hv ((permSum_sameCycle_inl y 1 p v).mp h)
    have h0b : ¬ y₀.SameCycle b (ι v) := fun h => permSum_not_sameCycle_lr y 1 v 1 h.symm
    have h0a : ¬ y₀.SameCycle a (ι v) := fun h => permSum_not_sameCycle_lr y 1 v 0 h.symm
    have h1p : ¬ y₁.SameCycle (ι p) (ι v) := by
      intro h
      rcases (sameCycle_mul_swap y₀ hny0_pb (ι v)).mp h with ha | hb
      · exact h0p ha
      · exact h0b hb
    have h1q : ¬ y₁.SameCycle (ι q) (ι v) := fun h => h1p (hy1_pq.trans h)
    have h1a : ¬ y₁.SameCycle a (ι v) := by
      intro h
      exact h0a ((sameCycle_mul_swap_other y₀ hny0_pa hny0_ba).mp h)
    have hnsc : ¬ y'.SameCycle (ι p) (ι v) := by
      intro h
      have hq : y'.SameCycle (ι q) (ι v) := hy'_qp.trans h
      rcases (sameCycle_mul_swap y₁ hny1_qa (ι v)).mp hq with ha | hb
      · exact h1q ha
      · exact h1a hb
    refine ⟨hnsc, ?_, fun w => ?_⟩
    · rw [oL_mul_swap_other y₁ h1q h1a, oL_mul_swap_other y₀ h0p h0b, hoLy0_inl v]
    · rw [sameCycle_mul_swap_other y₁ h1q h1a, sameCycle_mul_swap_other y₀ h0p h0b,
        hsc_y0_inl v w]
  -- Transitivity via {x', y'}
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']
    set G := Subgroup.closure ({x', y'} : Set (Perm (Fin (d + 2))))
    have hx'_mem : x' ∈ G := Subgroup.subset_closure (by simp)
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ v : Fin d, ∃ g ∈ G, g (ι v) = ι (y v) := by
      intro v
      have hsc : y'.SameCycle (ι v) (ι (y v)) := by
        by_cases hv : y.SameCycle p v
        · have hv' : y.SameCycle p (y v) := hv.trans ⟨1, by simp⟩
          exact (hy'_pres v hv).1.symm.trans (hy'_pres (y v) hv').1
        · exact (hy'_other v hv).2.2 (y v) |>.mpr ⟨1, by simp⟩
      rcases hsc with ⟨k, hk⟩
      exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
    have hreach_inl : ∀ v w : Fin d, ∃ g ∈ G, g (ι v) = ι w := by
      intro v w
      rcases (transitive_iff_xy hxyz).mp htr v w with ⟨g0, hg0, rfl⟩
      induction hg0 using Subgroup.closure_induction generalizing v with
      | mem s hs =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs1 | hs2
        · rw [hs1]; exact ⟨x', hx'_mem, permSum_inl x (swap 0 1) v⟩
        · rw [hs2]; exact hstep_y v
      | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
      | mul g1 g2 _ _ ih1 ih2 =>
        rcases ih2 v with ⟨k2, hk2, heq2⟩
        rcases ih1 (g2 v) with ⟨k1, hk1, heq1⟩
        exact ⟨k1 * k2, Subgroup.mul_mem G hk1 hk2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
      | inv g _ ih =>
        rcases ih (g⁻¹ v) with ⟨k, hk, heq⟩
        rw [perm_apply_inv] at heq
        exact ⟨k⁻¹, Subgroup.inv_mem G hk, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
    have hreach_p : ∀ w : Fin (d + 2), ∃ g ∈ G, g (ι p) = w := by
      intro w
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective w
      cases s with
      | inl v => exact hreach_inl p v
      | inr j =>
        fin_cases j
        · rcases hy'_pa with ⟨k, hk⟩
          exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
        · rcases hy'_pb with ⟨k, hk⟩
          exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
    intro u w
    rcases hreach_p u with ⟨gu, hgu, hu⟩
    rcases hreach_p w with ⟨gw, hgw, hw⟩
    exact ⟨gw * gu⁻¹, Subgroup.mul_mem G hgw (Subgroup.inv_mem G hgu), by
      rw [Perm.mul_apply, ← hu, perm_inv_apply, hw]⟩
  -- Analysis of z'
  have hz0_inl : ∀ v : Fin d, z₀ (ι v) = ι (z v) := fun v => permSum_inl z (swap 0 1) v
  have hoLz0_inl : ∀ v : Fin d, oL z₀ (ι v) = oL z v := fun v => permSum_oL_inl z (swap 0 1) v
  have hsc_z0_inl : ∀ v w : Fin d, z₀.SameCycle (ι v) (ι w) ↔ z.SameCycle v w :=
    fun v w => permSum_sameCycle_inl z (swap 0 1) v w
  have hnz0_pb : ¬ z₀.SameCycle (ι p) b := permSum_not_sameCycle_lr z (swap 0 1) p 1
  have hoLz0_b : oL z₀ b = 2 := by
    rw [show z₀ = permSum z (swap 0 1) from rfl,
      show b = finSumFinEquiv (Sum.inr (1 : Fin 2)) from rfl, permSum_oL_inr, r31p_oL_swap_fin2]
  have hfz1 : fullCycleType z₁ + {oL z p} = fullCycleType z + {oL z p + 2} := by
    have h := fullCycleType_swap_mul z₀ hnz0_pb
    rw [show z₀ = permSum z (swap 0 1) from rfl] at h
    rw [permSum_fullCycleType, r31p_fullCycleType_swap_fin2] at h
    rw [show oL (permSum z (swap 0 1)) (ι p) = oL z p from hoLz0_inl p,
      show oL (permSum z (swap 0 1)) b = 2 from hoLz0_b] at h
    have hp1 : ({oL z p, 2} : Multiset ℕ) = {oL z p} + {2} := rfl
    rw [hp1] at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hz0_ba : z₀.SameCycle b a := by
    refine (permSum_sameCycle_inr z (swap 0 1) 1 0).mpr ⟨1, ?_⟩
    simp
  have hz1_pa : z₁.SameCycle (ι p) a :=
    (sameCycle_swap_mul z₀ hnz0_pb a).mpr (Or.inr hz0_ba)
  have hoLz1_a : oL z₁ a = oL z p + 2 := by
    rw [← oL_of_sameCycle hz1_pa, oL_swap_mul_left z₀ hnz0_pb, hoLz0_inl p, hoLz0_b]
  obtain ⟨hz_per, hz_inj, _⟩ := r31p_pow_inj_and_period z p
  have hz1_a : z₁ a = ι p := by
    change swap (ι p) b (z₀ a) = ι p
    have hz0a : z₀ a = b := by
      change permSum z (swap 0 1) (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 1)
      rw [permSum_inr]; rfl
    rw [hz0a, swap_apply_right]
  have hz1_pow : ∀ i : ℕ, i < oL z p → (z₁ ^ (i + 1)) a = ι ((z ^ i) p) := by
    intro i
    induction i with
    | zero => intro _; simpa using hz1_a
    | succ i ih =>
      intro hi
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      change swap (ι p) b (z₀ (ι ((z ^ i) p))) = ι ((z ^ (i + 1)) p)
      rw [hz0_inl, show z ((z ^ i) p) = (z ^ (i + 1)) p by rw [pow_succ', Perm.mul_apply]]
      have hne1 : ι ((z ^ (i + 1)) p) ≠ ι p := by
        intro heq
        have h := hz_inj (i + 1) 0 hi (by omega) (by simpa using ι.injective heq)
        omega
      have hne2 : ι ((z ^ (i + 1)) p) ≠ b := fun heq =>
        Sum.inl_ne_inr (finSumFinEquiv.injective heq)
      exact swap_apply_of_ne_of_ne hne1 hne2
  have hz1_pow_b : (z₁ ^ (oL z p + 1)) a = b := by
    have hL : 0 < oL z p := oL_pos z p
    have heq : oL z p + 1 = (oL z p - 1 + 1) + 1 := by omega
    rw [heq, pow_succ', Perm.mul_apply, hz1_pow (oL z p - 1) (by omega)]
    change swap (ι p) b (z₀ (ι ((z ^ (oL z p - 1)) p))) = b
    have hz_step : z ((z ^ (oL z p - 1)) p) = (z ^ oL z p) p := by
      rw [← Perm.mul_apply, ← pow_succ', show oL z p - 1 + 1 = oL z p by omega]
    rw [hz0_inl, hz_step, hz_per]
    exact swap_apply_left (ι p) b
  have hz1_cnew : (z₁ ^ c_new) a = ι q := by
    have h := hz1_pow (c_new - 1) (by omega)
    rwa [show c_new - 1 + 1 = c_new by omega] at h
  have hsplit := r31p_fullCycleType_swap_mul_split z₁ a c_new hc1 (by rw [hoLz1_a]; omega)
  dsimp only at hsplit
  have hz'_eq : swap a ((z₁ ^ c_new) a) * z₁ = z' := by
    rw [hz1_cnew, swap_comm]
  rw [hz'_eq, hz1_cnew, hoLz1_a] at hsplit
  rcases hsplit with ⟨hns_aq, hoLz'_a, hoLz'_q, hfz'_raw, hz'_a_arc, hz'_q_arc, hz'_other⟩
  have hqb : z'.SameCycle (ι q) b := by
    have h := (hz'_q_arc (oL z p + 1 - c_new) (by omega)).2
    rwa [show c_new + (oL z p + 1 - c_new) = oL z p + 1 by omega, hz1_pow_b] at h
  have hns_ab : ¬ z'.SameCycle a b := fun h => hns_aq (h.trans hqb.symm)
  have hoLz'_b : oL z' b = oL z p + 2 - c_new := by
    rw [← oL_of_sameCycle hqb, hoLz'_q]
  have hfz' : fullCycleType z' + {oL z p} = fullCycleType z + {c_new, oL z p + 2 - c_new} := by
    have hsum : (fullCycleType z' + {oL z p}) + {oL z p + 2} =
        (fullCycleType z + {c_new, oL z p + 2 - c_new}) + {oL z p + 2} := by
      calc (fullCycleType z' + {oL z p}) + {oL z p + 2}
          = (fullCycleType z' + {oL z p + 2}) + {oL z p} := by ac_rfl
        _ = (fullCycleType z₁ + {c_new, oL z p + 2 - c_new}) + {oL z p} := by rw [hfz'_raw]
        _ = (fullCycleType z₁ + {oL z p}) + {c_new, oL z p + 2 - c_new} := by ac_rfl
        _ = (fullCycleType z + {oL z p + 2}) + {c_new, oL z p + 2 - c_new} := by rw [hfz1]
        _ = (fullCycleType z + {c_new, oL z p + 2 - c_new}) + {oL z p + 2} := by ac_rfl
    exact add_right_cancel hsum
  refine ⟨x', y', z', ι, a, b, hxyz', htr', hab, hxa, hxb, hfx, hfy', hfz',
    hns_ab, hoLz'_a, hoLz'_b, hy'_pa, hy'_pb, hoLy'_a, hoLy'_b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := (hz'_a_arc (i + 1) (by omega)).2
    rwa [hz1_pow i (by omega)] at h
  · intro i hi1 hi2
    have h := (hz'_q_arc (i + 1 - c_new) (by omega)).2
    rw [show c_new + (i + 1 - c_new) = i + 1 by omega, hz1_pow i hi2] at h
    exact hqb.symm.trans h
  · intro v
    exact ⟨permSum_inl x (swap 0 1) v, permSum_oL_inl x (swap 0 1) v,
      fun w => permSum_sameCycle_inl x (swap 0 1) v w⟩
  · exact hy'_pres
  · intro v hv
    exact ⟨(hy'_other v hv).1, (hy'_other v hv).2.1⟩
  · intro v hv
    have h0p : ¬ z₀.SameCycle (ι p) (ι v) := fun h => hv ((permSum_sameCycle_inl z (swap 0 1) p v).mp h)
    have h0b : ¬ z₀.SameCycle b (ι v) := fun h => permSum_not_sameCycle_lr z (swap 0 1) v 1 h.symm
    have h1p : ¬ z₁.SameCycle (ι p) (ι v) := by
      intro h
      rcases (sameCycle_swap_mul z₀ hnz0_pb (ι v)).mp h with ha | hb
      · exact h0p ha
      · exact h0b hb
    have h1a : ¬ z₁.SameCycle a (ι v) := fun h => h1p (hz1_pa.trans h)
    rcases hz'_other (ι v) h1a with ⟨hoL1, hna, hnq, hsc1, _⟩
    refine ⟨hna, fun h => hnq (hqb.trans h), ?_, fun w => ?_⟩
    · rw [hoL1, oL_swap_mul_other z₀ h0p h0b, hoLz0_inl v]
    · rw [hsc1 (ι w), sameCycle_swap_mul_other z₀ h0p h0b, hsc_z0_inl v w]
  · intro w
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective w
    cases s with
    | inl v => exact Or.inr (Or.inr ⟨v, rfl⟩)
    | inr j =>
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · intro v
    exact ⟨fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h),
      fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)⟩
  · intro hc_eq v hzv
    have hq_eq : q = p := by simp [q, hc_eq]
    have hne1 : ι (z v) ≠ ι p := fun heq => hzv (ι.injective heq)
    have hne2 : ι (z v) ≠ b := fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq)
    have hne3 : ι (z v) ≠ a := fun heq => Sum.inl_ne_inr (finSumFinEquiv.injective heq)
    change swap (ι q) a (swap (ι p) b (z₀ (ι v))) = ι (z v)
    rw [hq_eq, hz0_inl v, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne1 hne3]

private lemma r31p_insert_x2_split_z_aux {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (p : Fin d) (c_new : ℕ) (hc1 : 1 ≤ c_new) (hc2 : c_new ≤ oL z p + 1)
    (hy_same : y.SameCycle p ((z ^ (c_new - 1)) p)) :
    ∃ (x' y' z' : Perm (Fin (d + 2))) (ι : Fin d ↪ Fin (d + 2)) (a b : Fin (d + 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      a ≠ b ∧ x' a = b ∧ x' b = a ∧
      fullCycleType x' = fullCycleType x + {2} ∧
      fullCycleType y' + {oL y p} = fullCycleType y + {oL y p + 2} ∧
      fullCycleType z' + {oL z p} = fullCycleType z + {c_new, oL z p + 2 - c_new} ∧
      ¬ z'.SameCycle a b ∧ oL z' a = c_new ∧ oL z' b = oL z p + 2 - c_new ∧
      y'.SameCycle (ι p) a ∧ y'.SameCycle (ι p) b ∧ oL y' a = oL y p + 2 ∧ oL y' b = oL y p + 2 ∧
      (∀ i : ℕ, i < c_new - 1 → z'.SameCycle a (ι ((z ^ i) p))) ∧
      (∀ i : ℕ, c_new - 1 ≤ i → i < oL z p → z'.SameCycle b (ι ((z ^ i) p))) ∧
      (∀ v : Fin d, x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, y.SameCycle p v → y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y p + 2) ∧
      (∀ v : Fin d, ¬ y.SameCycle p v → ¬ y'.SameCycle (ι p) (ι v) ∧ oL y' (ι v) = oL y v) ∧
      (∀ v : Fin d, ¬ z.SameCycle p v → ¬ z'.SameCycle a (ι v) ∧ ¬ z'.SameCycle b (ι v) ∧
        oL z' (ι v) = oL z v ∧ (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) ∧
      (∀ w : Fin (d + 2), w = a ∨ w = b ∨ ∃ v : Fin d, ι v = w) ∧
      (∀ v : Fin d, ι v ≠ a ∧ ι v ≠ b) ∧
      (c_new = 1 → ∀ v : Fin d, z v ≠ p → z' (ι v) = ι (z v)) := by
  by_cases hle : c_new ≤ oL z p
  · exact r31p_insert_x2_split_z_le hxyz htr p c_new hc1 hle hy_same
  · have hce : c_new = oL z p + 1 := by omega
    have h1le : 1 ≤ oL z p := oL_pos z p
    rcases r31p_insert_x2_split_z_le hxyz htr p 1 le_rfl h1le (by simpa using SameCycle.refl y p) with
      ⟨x', y', z', ι, a0, b0, h1, h2, hab, hxa, hxb, hfx, hfy, hfz, hns, hoa, hob,
        hypa, hypb, hoya, hoyb, _, hzb_arc, hx_p, hy_s, hy_n, hz_n, hcover, hne_ab, _⟩
    refine ⟨x', y', z', ι, b0, a0, h1, h2, hab.symm, hxb, hxa, hfx, hfy, ?_,
      fun h => hns h.symm, ?_, ?_, hypb, hypa, hoyb, hoya, ?_, ?_, hx_p, hy_s, hy_n,
      fun v hv => ⟨(hz_n v hv).2.1, (hz_n v hv).1, (hz_n v hv).2.2⟩,
      fun w => by rcases hcover w with rfl | rfl | ⟨v, rfl⟩ <;> tauto,
      fun v => ⟨(hne_ab v).2, (hne_ab v).1⟩,
      fun hc1' => by omega⟩
    · rw [hce, show oL z p + 2 - (oL z p + 1) = 1 by omega]
      rw [show oL z p + 2 - 1 = oL z p + 1 by omega] at hfz
      have hswap : ({1, oL z p + 1} : Multiset ℕ) = {oL z p + 1, 1} := Multiset.cons_swap 1 (oL z p + 1) 0
      rwa [hswap] at hfz
    · rw [hob, hce]; omega
    · rw [hoa, hce]; omega
    · intro i hi
      exact hzb_arc i (by omega) (by omega)
    · intro i hi1 hi2
      omega

private lemma r31p_subdiv_x_any_y2_step {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hxu : x u ≠ u) :
    ∃ (x' y' z' : Perm (Fin (d + 2))) (ι : Fin d ↪ Fin (d + 2))
      (f_map : Fin d → Fin (d + 2)) (a b : Fin (d + 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      x' (ι u) = a ∧ x' a = ι u ∧ a ≠ ι u ∧
      fullCycleType x' = fullCycleType x + {2} ∧
      fullCycleType y' = fullCycleType y + {2} ∧
      (∀ v : Fin d, oL y' (ι v) = oL y v ∧
        (∀ w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w)) ∧
      (∀ v : Fin d, f_map v ≠ ι u ∧ f_map v ≠ a ∧ x' (f_map v) = f_map (x v) ∧
        oL x' (f_map v) = oL x v ∧ ¬ x'.SameCycle (ι u) (f_map v) ∧
        (∀ w : Fin d, x'.SameCycle (f_map v) (f_map w) ↔ x.SameCycle v w)) ∧
      f_map u = b ∧ (∀ v : Fin d, v ≠ u → f_map v = ι v) ∧
      z'.SameCycle (ι u) b ∧ z'.SameCycle (ι (x u)) a ∧
      (z.SameCycle u (x u) →
        fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 2} ∧
        z'.SameCycle (ι u) a ∧ oL z' (ι u) = oL z u + 2 ∧
        (∀ v : Fin d, z.SameCycle u v → z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z u + 2) ∧
        (∀ v : Fin d, ¬ z.SameCycle u v → ¬ z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z v ∧
          (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w))) ∧
      (¬ z.SameCycle u (x u) →
        fullCycleType z' + {oL z u, oL z (x u)} = fullCycleType z + {oL z u + 1, oL z (x u) + 1} ∧
        ¬ z'.SameCycle (ι u) (ι (x u)) ∧ ¬ z'.SameCycle (ι u) a ∧
        oL z' (ι u) = oL z u + 1 ∧ oL z' (ι (x u)) = oL z (x u) + 1 ∧ oL z' a = oL z (x u) + 1 ∧
        (∀ v : Fin d, z.SameCycle u v → z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z u + 1) ∧
        (∀ v : Fin d, z.SameCycle (x u) v → z'.SameCycle (ι (x u)) (ι v) ∧ oL z' (ι v) = oL z (x u) + 1) ∧
        (∀ v : Fin d, ¬ z.SameCycle u v → ¬ z.SameCycle (x u) v →
          ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
          oL z' (ι v) = oL z v ∧ (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w))) := by
  let ι : Fin d ↪ Fin (d + 2) :=
    ⟨fun i => finSumFinEquiv (Sum.inl i), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩
  let a : Fin (d + 2) := finSumFinEquiv (Sum.inr (0 : Fin 2))
  let b : Fin (d + 2) := finSumFinEquiv (Sum.inr (1 : Fin 2))
  let sb := swap (ι u) b
  let x₀ := permSum x (1 : Perm (Fin 2))
  let x₁ := sb * x₀ * sb
  let x' := swap (ι u) a * x₁
  let y' := permSum y (swap (0 : Fin 2) 1)
  let z₀ := permSum z (1 : Perm (Fin 2))
  let z₁ := z₀ * sb
  let z' := z₁ * swap (ι (x u)) a
  let f_map : Fin d → Fin (d + 2) := fun v => sb (ι v)
  have hab : a ≠ b := fun h => by
    have : (0 : Fin 2) = 1 := Sum.inr.inj (finSumFinEquiv.injective h)
    exact absurd this (by decide)
  have ha_ne_inl : ∀ v : Fin d, a ≠ ι v := fun v h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hb_ne_inl : ∀ v : Fin d, b ≠ ι v := fun v h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
  have hxu_ne : ι (x u) ≠ ι u := fun h => hxu (ι.injective h)
  have hx1_u : x₁ (ι u) = ι u := by
    change sb (x₀ (sb (ι u))) = ι u
    rw [swap_apply_left]
    have hx0b : x₀ b = b := by
      change permSum x 1 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 1)
      rw [permSum_inr]; rfl
    rw [hx0b, swap_apply_right]
  have hx1_a : x₁ a = a := by
    change sb (x₀ (sb a)) = a
    rw [swap_apply_of_ne_of_ne (ha_ne_inl u) hab]
    have hx0a : x₀ a = a := by
      change permSum x 1 (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 0)
      rw [permSum_inr]; rfl
    rw [hx0a, swap_apply_of_ne_of_ne (ha_ne_inl u) hab]
  have hx'_u : x' (ι u) = a := by
    change swap (ι u) a (x₁ (ι u)) = a
    rw [hx1_u, swap_apply_left]
  have hx'_a : x' a = ι u := by
    change swap (ι u) a (x₁ a) = ι u
    rw [hx1_a, swap_apply_right]
  have hf_u : f_map u = b := swap_apply_left (ι u) b
  have hf_ne : ∀ v : Fin d, v ≠ u → f_map v = ι v := fun v hv =>
    swap_apply_of_ne_of_ne (fun h => hv (ι.injective h)) (hb_ne_inl v).symm
  have hf_ne_u : ∀ v : Fin d, f_map v ≠ ι u := by
    intro v
    by_cases hv : v = u
    · subst hv; rw [hf_u]; exact hb_ne_inl v
    · rw [hf_ne v hv]; exact fun h => hv (ι.injective h)
  have hf_ne_a : ∀ v : Fin d, f_map v ≠ a := by
    intro v
    by_cases hv : v = u
    · subst hv; rw [hf_u]; exact hab.symm
    · rw [hf_ne v hv]; exact (ha_ne_inl v).symm
  have hx0_inl : ∀ v : Fin d, x₀ (ι v) = ι (x v) := fun v => permSum_inl x 1 v
  have hoLx0_inl : ∀ v : Fin d, oL x₀ (ι v) = oL x v := fun v => permSum_oL_inl x 1 v
  have hsc_x0_inl : ∀ v w : Fin d, x₀.SameCycle (ι v) (ι w) ↔ x.SameCycle v w :=
    fun v w => permSum_sameCycle_inl x 1 v w
  have hy'_inl : ∀ v : Fin d, y' (ι v) = ι (y v) := fun v => permSum_inl y (swap 0 1) v
  have hz0_inl : ∀ v : Fin d, z₀ (ι v) = ι (z v) := fun v => permSum_inl z 1 v
  have hoLz0_inl : ∀ v : Fin d, oL z₀ (ι v) = oL z v := fun v => permSum_oL_inl z 1 v
  have hsc_z0_inl : ∀ v w : Fin d, z₀.SameCycle (ι v) (ι w) ↔ z.SameCycle v w :=
    fun v w => permSum_sameCycle_inl z 1 v w
  have hsb_inv : ∀ w : Fin (d + 2), sb (sb w) = w := fun w => by
    rw [← Perm.mul_apply, swap_mul_self]; rfl
  have hx1_f : ∀ v : Fin d, x₁ (f_map v) = f_map (x v) := by
    intro v
    change sb (x₀ (sb (sb (ι v)))) = sb (ι (x v))
    rw [hsb_inv, hx0_inl]
  have hx'_f : ∀ v : Fin d, x' (f_map v) = f_map (x v) := by
    intro v
    change swap (ι u) a (x₁ (f_map v)) = f_map (x v)
    rw [hx1_f, swap_apply_of_ne_of_ne (hf_ne_u (x v)) (hf_ne_a (x v))]
  -- Prove x' * y' * z' = 1 pointwise
  have hyz : ∀ v : Fin d, y (z v) = x⁻¹ v := by
    intro v
    have h1 : x (y (z v)) = v := by
      have := congrArg (fun p : Perm (Fin d) => p v) hxyz
      simpa [Perm.mul_apply] using this
    exact (Perm.eq_inv_iff_eq).mpr h1
  have hy'_a : y' a = b := by
    change permSum y (swap 0 1) (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 1)
    rw [permSum_inr]; rfl
  have hy'_b : y' b = a := by
    change permSum y (swap 0 1) (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 0)
    rw [permSum_inr]; rfl
  have hz0_a : z₀ a = a := by
    change permSum z 1 (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 0)
    rw [permSum_inr]; rfl
  have hz0_b : z₀ b = b := by
    change permSum z 1 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 1)
    rw [permSum_inr]; rfl
  have hxyz' : x' * y' * z' = 1 := by
    apply Equiv.ext
    intro w
    change x' (y' (z' w)) = w
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective w
    cases s with
    | inr j =>
      fin_cases j
      · change x' (y' (z₀ (sb (swap (ι (x u)) a a)))) = a
        rw [swap_apply_right, swap_apply_of_ne_of_ne hxu_ne (hb_ne_inl (x u)).symm,
          hz0_inl, hy'_inl, hyz, perm_inv_apply, hx'_u]
      · change x' (y' (z₀ (sb (swap (ι (x u)) a b)))) = b
        rw [swap_apply_of_ne_of_ne (hb_ne_inl (x u)) hab.symm, swap_apply_right,
          hz0_inl, hy'_inl, hyz]
        have hxinv_ne : x⁻¹ u ≠ u := fun h => hxu ((Perm.inv_eq_iff_eq).mp h).symm
        rw [← hf_ne (x⁻¹ u) hxinv_ne, hx'_f, perm_apply_inv, hf_u]
    | inl v =>
      by_cases hvu : v = u
      · subst hvu
        change x' (y' (z₀ (sb (swap (ι (x v)) a (ι v))))) = ι v
        rw [swap_apply_of_ne_of_ne hxu_ne.symm (ha_ne_inl v).symm, swap_apply_left,
          hz0_b, hy'_b, hx'_a]
      · by_cases hvxu : v = x u
        · subst hvxu
          change x' (y' (z₀ (sb (swap (ι (x u)) a (ι (x u)))))) = ι (x u)
          rw [swap_apply_left, swap_apply_of_ne_of_ne (ha_ne_inl u) hab, hz0_a, hy'_a,
            ← hf_u, hx'_f, hf_ne (x u) hxu]
        · change x' (y' (z₀ (sb (swap (ι (x u)) a (ι v))))) = ι v
          have h1 : ι v ≠ ι (x u) := fun h => hvxu (ι.injective h)
          have h2 : ι v ≠ ι u := fun h => hvu (ι.injective h)
          rw [swap_apply_of_ne_of_ne h1 (ha_ne_inl v).symm,
            swap_apply_of_ne_of_ne h2 (hb_ne_inl v).symm,
            hz0_inl, hy'_inl, hyz]
          have hxinv_ne : x⁻¹ v ≠ u := fun h => hvxu (by rw [← h, perm_apply_inv])
          rw [← hf_ne (x⁻¹ v) hxinv_ne, hx'_f, perm_apply_inv, hf_ne v hvu]
  -- Cycle types of x' and y'
  have hfx1 : fullCycleType x₁ = fullCycleType x + {1, 1} := by
    have hinv : sb⁻¹ = sb := swap_inv (ι u) b
    have hconj : x₁ = sb * x₀ * sb⁻¹ := by rw [hinv]
    rw [hconj, fullCycleType_conj, permSum_fullCycleType, r31p_fullCycleType_one_fin2]
  have hnx1_ua : ¬ x₁.SameCycle (ι u) a := by
    rw [r31p_sameCycle_of_fixed hx1_u]
    exact (ha_ne_inl u).symm
  have hfx' : fullCycleType x' = fullCycleType x + {2} := by
    have h := fullCycleType_swap_mul x₁ hnx1_ua
    rw [hfx1, (oL_eq_one_iff x₁ (ι u)).mpr hx1_u, (oL_eq_one_iff x₁ a).mpr hx1_a] at h
    simpa [add_assoc, add_comm] using h
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    rw [permSum_fullCycleType, r31p_fullCycleType_swap_fin2]
  -- x' on f_map
  have hx'_f_props : ∀ v : Fin d, f_map v ≠ ι u ∧ f_map v ≠ a ∧ x' (f_map v) = f_map (x v) ∧
      oL x' (f_map v) = oL x v ∧ ¬ x'.SameCycle (ι u) (f_map v) ∧
      (∀ w : Fin d, x'.SameCycle (f_map v) (f_map w) ↔ x.SameCycle v w) := by
    intro v
    have hnu : ¬ x₁.SameCycle (ι u) (f_map v) := by
      rw [r31p_sameCycle_of_fixed hx1_u]
      exact (hf_ne_u v).symm
    have hna : ¬ x₁.SameCycle a (f_map v) := by
      rw [r31p_sameCycle_of_fixed hx1_a]
      exact (hf_ne_a v).symm
    have hinv : sb⁻¹ = sb := swap_inv (ι u) b
    have hconj : x₁ = sb * x₀ * sb⁻¹ := by rw [hinv]
    refine ⟨hf_ne_u v, hf_ne_a v, hx'_f v, ?_, ?_, fun w => ?_⟩
    · rw [oL_swap_mul_other x₁ hnu hna, hconj, r31p_oL_conj, hoLx0_inl v]
    · intro hsc
      rcases (sameCycle_swap_mul x₁ hnx1_ua (f_map v)).mp hsc with h1 | h2
      · exact hnu h1
      · exact hna h2
    · rw [sameCycle_swap_mul_other x₁ hnu hna, hconj, r31p_sameCycle_conj, hsc_x0_inl v w]
  -- Analysis of z' (both same and diff cases, plus common properties)
  have hnz0_ub : ¬ z₀.SameCycle (ι u) b := permSum_not_sameCycle_lr z 1 u 1
  have hoLz0_b : oL z₀ b = 1 := (oL_eq_one_iff z₀ b).mpr hz0_b
  have hoLz0_a : oL z₀ a = 1 := (oL_eq_one_iff z₀ a).mpr hz0_a
  have hfz1 : fullCycleType z₁ + {oL z u} = fullCycleType z + {oL z u + 1} + {1} := by
    have h := fullCycleType_mul_swap z₀ hnz0_ub
    rw [show z₀ = permSum z 1 from rfl] at h
    rw [permSum_fullCycleType, r31p_fullCycleType_one_fin2] at h
    rw [show oL (permSum z 1) (ι u) = oL z u from hoLz0_inl u,
      show oL (permSum z 1) b = 1 from hoLz0_b] at h
    have hp1 : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    have hp2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp1, hp2] at h
    have h1 : (fullCycleType z₁ + {oL z u}) + {1} = (fullCycleType z + {oL z u + 1} + {1}) + {1} := by
      calc (fullCycleType z₁ + {oL z u}) + {1}
          = fullCycleType z₁ + ({oL z u} + {1}) := by ac_rfl
        _ = fullCycleType z + ({1} + {1}) + {oL z u + 1} := h
        _ = (fullCycleType z + {oL z u + 1} + {1}) + {1} := by ac_rfl
    exact add_right_cancel h1
  have hz1_a_fix : z₁ a = a := by
    change z₀ (sb a) = a
    rw [swap_apply_of_ne_of_ne (ha_ne_inl u) hab, hz0_a]
  have hnz1_xua : ¬ z₁.SameCycle (ι (x u)) a := by
    intro h
    have h' := (r31p_sameCycle_of_fixed hz1_a_fix).mp h.symm
    exact ha_ne_inl (x u) h'
  have hoLz1_a : oL z₁ a = 1 := (oL_eq_one_iff z₁ a).mpr hz1_a_fix
  have hz1_ub : z₁.SameCycle (ι u) b :=
    (sameCycle_mul_swap z₀ hnz0_ub b).mpr (Or.inr (SameCycle.refl _ b))
  have hz1_pres_sc : ∀ v w : Fin d, z.SameCycle v w → z₁.SameCycle (ι v) (ι w) := by
    intro v w hvw
    by_cases hv : z.SameCycle u v
    · have hw : z.SameCycle u w := hv.trans hvw
      have h1 := (sameCycle_mul_swap z₀ hnz0_ub (ι v)).mpr (Or.inl ((permSum_sameCycle_inl z 1 u v).mpr hv))
      have h2 := (sameCycle_mul_swap z₀ hnz0_ub (ι w)).mpr (Or.inl ((permSum_sameCycle_inl z 1 u w).mpr hw))
      exact h1.symm.trans h2
    · have h0u : ¬ z₀.SameCycle (ι u) (ι v) := fun h => hv ((permSum_sameCycle_inl z 1 u v).mp h)
      have h0b : ¬ z₀.SameCycle b (ι v) := fun h => permSum_not_sameCycle_lr z 1 v 1 h.symm
      exact (sameCycle_mul_swap_other z₀ h0u h0b).mpr ((permSum_sameCycle_inl z 1 v w).mpr hvw)
  have hz'_pres_z1 : ∀ p q : Fin (d + 2), z₁.SameCycle p q → z'.SameCycle p q := by
    intro p q hpq
    by_cases hp : z₁.SameCycle (ι (x u)) p
    · have hq : z₁.SameCycle (ι (x u)) q := hp.trans hpq
      have h1 := (sameCycle_mul_swap z₁ hnz1_xua p).mpr (Or.inl hp)
      have h2 := (sameCycle_mul_swap z₁ hnz1_xua q).mpr (Or.inl hq)
      exact h1.symm.trans h2
    · by_cases hpa : z₁.SameCycle a p
      · have hqa : z₁.SameCycle a q := hpa.trans hpq
        have h1 := (sameCycle_mul_swap z₁ hnz1_xua p).mpr (Or.inr hpa)
        have h2 := (sameCycle_mul_swap z₁ hnz1_xua q).mpr (Or.inr hqa)
        exact h1.symm.trans h2
      · exact (sameCycle_mul_swap_other z₁ hp hpa).mpr hpq
  have hz'_ub : z'.SameCycle (ι u) b := hz'_pres_z1 _ _ hz1_ub
  have hz'_xua : z'.SameCycle (ι (x u)) a :=
    (sameCycle_mul_swap z₁ hnz1_xua a).mpr (Or.inr (SameCycle.refl _ a))
  -- Transitivity via {y', z'}
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_z : ∀ v : Fin d, ∃ g ∈ G, g (ι v) = ι (z v) := by
      intro v
      have hsc : z'.SameCycle (ι v) (ι (z v)) :=
        hz'_pres_z1 _ _ (hz1_pres_sc v (z v) ⟨1, by simp⟩)
      rcases hsc with ⟨k, hk⟩
      exact ⟨z' ^ k, Subgroup.zpow_mem G hz'_mem k, hk⟩
    have hreach_inl : ∀ v w : Fin d, ∃ g ∈ G, g (ι v) = ι w := by
      intro v w
      rcases (transitive_iff_yz hxyz).mp htr v w with ⟨g0, hg0, rfl⟩
      induction hg0 using Subgroup.closure_induction generalizing v with
      | mem s hs =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs1 | hs2
        · rw [hs1]; exact ⟨y', hy'_mem, hy'_inl v⟩
        · rw [hs2]; exact hstep_z v
      | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
      | mul g1 g2 _ _ ih1 ih2 =>
        rcases ih2 v with ⟨k2, hk2, heq2⟩
        rcases ih1 (g2 v) with ⟨k1, hk1, heq1⟩
        exact ⟨k1 * k2, Subgroup.mul_mem G hk1 hk2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
      | inv g _ ih =>
        rcases ih (g⁻¹ v) with ⟨k, hk, heq⟩
        rw [perm_apply_inv] at heq
        exact ⟨k⁻¹, Subgroup.inv_mem G hk, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
    have hreach_u : ∀ w : Fin (d + 2), ∃ g ∈ G, g (ι u) = w := by
      intro w
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective w
      cases s with
      | inl v => exact hreach_inl u v
      | inr j =>
        fin_cases j
        · rcases hz'_ub with ⟨k, hk⟩
          exact ⟨y' * z' ^ k, Subgroup.mul_mem G hy'_mem (Subgroup.zpow_mem G hz'_mem k), by
            rw [Perm.mul_apply, hk, hy'_b]; rfl⟩
        · rcases hz'_ub with ⟨k, hk⟩
          exact ⟨z' ^ k, Subgroup.zpow_mem G hz'_mem k, hk⟩
    intro p q
    rcases hreach_u p with ⟨gp, hgp, hp⟩
    rcases hreach_u q with ⟨gq, hgq, hq⟩
    exact ⟨gq * gp⁻¹, Subgroup.mul_mem G hgq (Subgroup.inv_mem G hgp), by
      rw [Perm.mul_apply, ← hp, perm_inv_apply, hq]⟩
  have hoLz1_u : oL z₁ (ι u) = oL z u + 1 := by
    rw [oL_mul_swap_left z₀ hnz0_ub, hoLz0_inl u, hoLz0_b]
  refine ⟨x', y', z', ι, f_map, a, b, hxyz', htr', hx'_u, hx'_a, ha_ne_inl u, hfx', hfy',
    fun v => ⟨permSum_oL_inl y (swap 0 1) v, fun w => permSum_sameCycle_inl y (swap 0 1) v w⟩,
    hx'_f_props, hf_u, hf_ne, hz'_ub, hz'_xua, ?_, ?_⟩
  · -- Case: z.SameCycle u (x u)
    intro hsame
    have hz1_uxu : z₁.SameCycle (ι u) (ι (x u)) := hz1_pres_sc u (x u) hsame
    have hoLz1_xu : oL z₁ (ι (x u)) = oL z u + 1 := by
      rw [← oL_of_sameCycle hz1_uxu, hoLz1_u]
    have hfz' : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 2} := by
      have h := fullCycleType_mul_swap z₁ hnz1_xua
      rw [hoLz1_xu, hoLz1_a] at h
      have hp1 : ({oL z u + 1, 1} : Multiset ℕ) = {oL z u + 1} + {1} := rfl
      rw [hp1] at h
      have hsum : (fullCycleType z' + {oL z u}) + ({oL z u + 1} + {1}) =
          (fullCycleType z + {oL z u + 2}) + ({oL z u + 1} + {1}) := by
        calc (fullCycleType z' + {oL z u}) + ({oL z u + 1} + {1})
            = (fullCycleType z' + ({oL z u + 1} + {1})) + {oL z u} := by ac_rfl
          _ = (fullCycleType z₁ + {oL z u + 1 + 1}) + {oL z u} := by rw [h]
          _ = (fullCycleType z₁ + {oL z u}) + {oL z u + 2} := by
                rw [show oL z u + 1 + 1 = oL z u + 2 by omega]; ac_rfl
          _ = (fullCycleType z + {oL z u + 1} + {1}) + {oL z u + 2} := by rw [hfz1]
          _ = (fullCycleType z + {oL z u + 2}) + ({oL z u + 1} + {1}) := by ac_rfl
      exact add_right_cancel hsum
    have hz'_uxu : z'.SameCycle (ι u) (ι (x u)) := hz'_pres_z1 _ _ hz1_uxu
    have hz'_ua : z'.SameCycle (ι u) a := hz'_uxu.trans hz'_xua
    have hoLz'_u : oL z' (ι u) = oL z u + 2 := by
      rw [oL_of_sameCycle hz'_uxu, oL_mul_swap_left z₁ hnz1_xua, hoLz1_xu, hoLz1_a]
    refine ⟨hfz', hz'_ua, hoLz'_u, ?_, ?_⟩
    · intro v hv
      have hsc : z'.SameCycle (ι u) (ι v) := hz'_pres_z1 _ _ (hz1_pres_sc u v hv)
      exact ⟨hsc, by rw [← oL_of_sameCycle hsc, hoLz'_u]⟩
    · intro v hv
      have h0u : ¬ z₀.SameCycle (ι u) (ι v) := fun h => hv ((hsc_z0_inl u v).mp h)
      have h0b : ¬ z₀.SameCycle b (ι v) := fun h => permSum_not_sameCycle_lr z 1 v 1 h.symm
      have h1u : ¬ z₁.SameCycle (ι u) (ι v) := by
        intro h
        rcases (sameCycle_mul_swap z₀ hnz0_ub (ι v)).mp h with h1 | h2
        · exact h0u h1
        · exact h0b h2
      have h1xu : ¬ z₁.SameCycle (ι (x u)) (ι v) := fun h => h1u (hz1_uxu.trans h)
      have h1a : ¬ z₁.SameCycle a (ι v) := by
        rw [r31p_sameCycle_of_fixed hz1_a_fix]
        exact ha_ne_inl v
      have hnsc : ¬ z'.SameCycle (ι u) (ι v) := by
        intro h
        have h' : z'.SameCycle (ι (x u)) (ι v) := hz'_uxu.symm.trans h
        rcases (sameCycle_mul_swap z₁ hnz1_xua (ι v)).mp h' with h1 | h2
        · exact h1xu h1
        · exact h1a h2
      refine ⟨hnsc, ?_, fun w => ?_⟩
      · rw [oL_mul_swap_other z₁ h1xu h1a, oL_mul_swap_other z₀ h0u h0b, hoLz0_inl v]
      · rw [sameCycle_mul_swap_other z₁ h1xu h1a, sameCycle_mul_swap_other z₀ h0u h0b,
          hsc_z0_inl v w]
  · -- Case: ¬ z.SameCycle u (x u)
    intro hdiff
    have h0u_xu : ¬ z₀.SameCycle (ι u) (ι (x u)) := fun h =>
      hdiff ((hsc_z0_inl u (x u)).mp h)
    have h0b_xu : ¬ z₀.SameCycle b (ι (x u)) := fun h =>
      permSum_not_sameCycle_lr z 1 (x u) 1 h.symm
    have h1u_xu : ¬ z₁.SameCycle (ι u) (ι (x u)) := by
      intro h
      rcases (sameCycle_mul_swap z₀ hnz0_ub (ι (x u))).mp h with h1 | h2
      · exact h0u_xu h1
      · exact h0b_xu h2
    have hoLz1_xu : oL z₁ (ι (x u)) = oL z (x u) := by
      rw [oL_mul_swap_other z₀ h0u_xu h0b_xu, hoLz0_inl (x u)]
    have hfz' : fullCycleType z' + {oL z u, oL z (x u)} =
        fullCycleType z + {oL z u + 1, oL z (x u) + 1} := by
      have h := fullCycleType_mul_swap z₁ hnz1_xua
      rw [hoLz1_xu, hoLz1_a] at h
      have hp1 : ({oL z (x u), 1} : Multiset ℕ) = {oL z (x u)} + {1} := rfl
      have hpL : ({oL z u, oL z (x u)} : Multiset ℕ) = {oL z u} + {oL z (x u)} := rfl
      have hpR : ({oL z u + 1, oL z (x u) + 1} : Multiset ℕ) =
          {oL z u + 1} + {oL z (x u) + 1} := rfl
      rw [hp1] at h
      rw [hpL, hpR]
      have hsum : (fullCycleType z' + ({oL z u} + {oL z (x u)})) + {1} =
          (fullCycleType z + ({oL z u + 1} + {oL z (x u) + 1})) + {1} := by
        calc (fullCycleType z' + ({oL z u} + {oL z (x u)})) + {1}
            = (fullCycleType z' + ({oL z (x u)} + {1})) + {oL z u} := by ac_rfl
          _ = (fullCycleType z₁ + {oL z (x u) + 1}) + {oL z u} := by rw [h]
          _ = (fullCycleType z₁ + {oL z u}) + {oL z (x u) + 1} := by ac_rfl
          _ = (fullCycleType z + {oL z u + 1} + {1}) + {oL z (x u) + 1} := by rw [hfz1]
          _ = (fullCycleType z + ({oL z u + 1} + {oL z (x u) + 1})) + {1} := by ac_rfl
      exact add_right_cancel hsum
    have h1a_u : ¬ z₁.SameCycle a (ι u) := by
      rw [r31p_sameCycle_of_fixed hz1_a_fix]
      exact ha_ne_inl u
    have hns_uxu : ¬ z'.SameCycle (ι u) (ι (x u)) := by
      intro h
      rcases (sameCycle_mul_swap z₁ hnz1_xua (ι u)).mp h.symm with h1 | h2
      · exact h1u_xu h1.symm
      · exact h1a_u h2
    have hns_ua : ¬ z'.SameCycle (ι u) a := fun h => hns_uxu (h.trans hz'_xua.symm)
    have hoLz'_u : oL z' (ι u) = oL z u + 1 := by
      rw [oL_mul_swap_other z₁ (fun h => h1u_xu h.symm) h1a_u, hoLz1_u]
    have hoLz'_xu : oL z' (ι (x u)) = oL z (x u) + 1 := by
      rw [oL_mul_swap_left z₁ hnz1_xua, hoLz1_xu, hoLz1_a]
    have hoLz'_a : oL z' a = oL z (x u) + 1 := by
      rw [← oL_of_sameCycle hz'_xua, hoLz'_xu]
    refine ⟨hfz', hns_uxu, hns_ua, hoLz'_u, hoLz'_xu, hoLz'_a, ?_, ?_, ?_⟩
    · intro v hv
      have hsc : z'.SameCycle (ι u) (ι v) := hz'_pres_z1 _ _ (hz1_pres_sc u v hv)
      exact ⟨hsc, by rw [← oL_of_sameCycle hsc, hoLz'_u]⟩
    · intro v hv
      have hsc : z'.SameCycle (ι (x u)) (ι v) := hz'_pres_z1 _ _ (hz1_pres_sc (x u) v hv)
      exact ⟨hsc, by rw [← oL_of_sameCycle hsc, hoLz'_xu]⟩
    · intro v hnu hnxu
      have h0u : ¬ z₀.SameCycle (ι u) (ι v) := fun h => hnu ((permSum_sameCycle_inl z 1 u v).mp h)
      have h0b : ¬ z₀.SameCycle b (ι v) := fun h => permSum_not_sameCycle_lr z 1 v 1 h.symm
      have h1u : ¬ z₁.SameCycle (ι u) (ι v) := by
        intro h
        rcases (sameCycle_mul_swap z₀ hnz0_ub (ι v)).mp h with h1 | h2
        · exact h0u h1
        · exact h0b h2
      have h1xu : ¬ z₁.SameCycle (ι (x u)) (ι v) := by
        intro h
        have h0 := (sameCycle_mul_swap_other z₀ h0u_xu h0b_xu).mp h
        exact hnxu ((permSum_sameCycle_inl z 1 (x u) v).mp h0)
      have h1a : ¬ z₁.SameCycle a (ι v) := by
        rw [r31p_sameCycle_of_fixed hz1_a_fix]
        exact ha_ne_inl v
      have hns_uv : ¬ z'.SameCycle (ι u) (ι v) := by
        intro h
        have h' : z₁.SameCycle (ι u) (ι v) :=
          (sameCycle_mul_swap_other z₁ (fun hc => h1u_xu hc.symm) h1a_u).mp h
        exact h1u h'
      have hns_xuv : ¬ z'.SameCycle (ι (x u)) (ι v) := by
        intro h
        rcases (sameCycle_mul_swap z₁ hnz1_xua (ι v)).mp h with h1 | h2
        · exact h1xu h1
        · exact h1a h2
      refine ⟨hns_uv, hns_xuv, ?_, fun w => ?_⟩
      · rw [oL_mul_swap_other z₁ h1xu h1a, oL_mul_swap_other z₀ h0u h0b, hoLz0_inl v]
      · rw [sameCycle_mul_swap_other z₁ h1xu h1a, sameCycle_mul_swap_other z₀ h0u h0b,
          hsc_z0_inl v w]

private lemma r31p_subdiv_x_any_y2_same_iter {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hxu : x u ≠ u) (hz_same : z.SameCycle u (x u)) (t : ℕ) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * t))) (ι : Fin d ↪ Fin (d + 2 * t))
      (f_map : Fin d → Fin (d + 2 * t)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate t 2 ∧
      fullCycleType y' = fullCycleType y + Multiset.replicate t 2 ∧
      fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 2 * t} ∧
      oL z' (ι u) = oL z u + 2 * t ∧
      (∀ v : Fin d, oL y' (ι v) = oL y v ∧
        (∀ w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w)) ∧
      (∀ v : Fin d, x.SameCycle u v →
        oL x' (f_map v) = oL x u ∧ x'.SameCycle (f_map u) (f_map v) ∧ z'.SameCycle (ι v) (f_map v)) ∧
      (∀ v : Fin d, ¬ x.SameCycle u v → x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, z.SameCycle u v → z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z u + 2 * t) ∧
      (∀ v : Fin d, ¬ z.SameCycle u v → ¬ z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z v ∧
        (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) := by
  induction t generalizing d x y z u with
  | zero =>
    refine ⟨x, y, z, Function.Embedding.refl _, id, hxyz, htr, by simp, by simp, by simp, by simp,
      fun _ => ⟨rfl, fun _ => Iff.rfl⟩,
      fun v hv => ⟨(oL_of_sameCycle hv).symm, hv, SameCycle.refl _ _⟩,
      fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl⟩,
      fun v hv => ⟨hv, by simp [oL_of_sameCycle hv]⟩,
      fun _ hv => ⟨hv, rfl, fun _ => Iff.rfl⟩⟩
  | succ t ih =>
    rcases r31p_subdiv_x_any_y2_step hxyz htr u hxu with
      ⟨x1, y1, z1, ι1, f1, a1, b1, hxyz1, htr1, hx1_u, _, ha1_ne, hfx1, hfy1, hy1_p,
        hf1_p, hf1_u, hf1_ne, hz1_ub, _, hsame1, _⟩
    rcases hsame1 hz_same with ⟨hfz1, hz1_ua, hoLz1_u, hz1_s, hz1_n⟩
    have hx1_u_ne : x1 (ι1 u) ≠ ι1 u := by rw [hx1_u]; exact ha1_ne
    have hz1_same_u : z1.SameCycle (ι1 u) (x1 (ι1 u)) := by rw [hx1_u]; exact hz1_ua
    rcases ih hxyz1 htr1 (ι1 u) hx1_u_ne hz1_same_u with
      ⟨x2, y2, z2, ι2, _, hxyz2, htr2, hfx2, hfy2, hfz2, hoLz2_u, hy2_p, _, hx2_n, hz2_s, hz2_n⟩
    have hdim : (d + 2) + 2 * t = d + 2 * (t + 1) := by omega
    let e := finCongr hdim
    rcases r31p_finCongr_props hdim x2 y2 z2 with
      ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
    let x' := e.permCongr x2
    let y' := e.permCongr y2
    let z' := e.permCongr z2
    let ι : Fin d ↪ Fin (d + 2 * (t + 1)) := (ι1.trans ι2).trans e.toEmbedding
    let f_map : Fin d → Fin (d + 2 * (t + 1)) := fun v => e (ι2 (f1 v))
    have hfx' : fullCycleType x' = fullCycleType x + Multiset.replicate (t + 1) 2 := by
      rw [hc_fx, hfx2, hfx1, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfy' : fullCycleType y' = fullCycleType y + Multiset.replicate (t + 1) 2 := by
      rw [hc_fy, hfy2, hfy1, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfz' : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 2 * (t + 1)} := by
      rw [hc_fz]
      rw [hoLz1_u] at hfz2
      have hsum : (fullCycleType z2 + {oL z u}) + {oL z u + 2} =
          (fullCycleType z + {oL z u + 2 * (t + 1)}) + {oL z u + 2} := by
        calc (fullCycleType z2 + {oL z u}) + {oL z u + 2}
            = (fullCycleType z2 + {oL z u + 2}) + {oL z u} := by ac_rfl
          _ = (fullCycleType z1 + {oL z u + 2 + 2 * t}) + {oL z u} := by rw [hfz2]
          _ = (fullCycleType z1 + {oL z u}) + {oL z u + 2 + 2 * t} := by ac_rfl
          _ = (fullCycleType z + {oL z u + 2}) + {oL z u + 2 + 2 * t} := by rw [hfz1]
          _ = (fullCycleType z + {oL z u + 2 * (t + 1)}) + {oL z u + 2} := by
                rw [show oL z u + 2 * (t + 1) = oL z u + 2 + 2 * t by omega]; ac_rfl
      exact add_right_cancel hsum
    refine ⟨x', y', z', ι, f_map, hc_xyz hxyz2, hc_tr htr2, hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change oL z' (e (ι2 (ι1 u))) = _
      rw [(hc_oL _).2.2, hoLz2_u, hoLz1_u]; omega
    · intro v
      refine ⟨?_, fun w => ?_⟩
      · change oL y' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.1, (hy2_p (ι1 v)).1, (hy1_p v).1]
      · change y'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).2.1, (hy2_p (ι1 v)).2 (ι1 w), (hy1_p v).2 w]
    · intro v hv
      have h1 := hf1_p v
      have h2 := hx2_n (f1 v) h1.2.2.2.2.1
      have h2u := hx2_n (f1 u) (hf1_p u).2.2.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · change oL x' (e (ι2 (f1 v))) = oL x u
        rw [(hc_oL _).1, h2.2.1, h1.2.2.2.1, ← oL_of_sameCycle hv]
      · change x'.SameCycle (e (ι2 (f1 u))) (e (ι2 (f1 v)))
        rw [(hc_sc _ _).1, h2u.2.2 (f1 v), (hf1_p u).2.2.2.2.2 v]
        exact hv
      · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (f1 v)))
        rw [(hc_sc _ _).2.2]
        by_cases hvu : v = u
        · subst hvu
          rw [hf1_u]
          exact (hz2_s b1 hz1_ub).1
        · rw [hf1_ne v hvu]
    · intro v hv
      have hne : v ≠ u := fun h => hv (h ▸ SameCycle.refl x u)
      have hne_x : x v ≠ u := fun h => hv (h ▸ ⟨-1, by rw [zpow_neg_one]; exact (Perm.inv_eq_iff_eq).mpr rfl⟩)
      have hf_eq : f1 v = ι1 v := hf1_ne v hne
      have hfx_eq : f1 (x v) = ι1 (x v) := hf1_ne (x v) hne_x
      have h1 := hf1_p v
      rw [hf_eq] at h1
      have h2 := hx2_n (ι1 v) h1.2.2.2.2.1
      refine ⟨?_, ?_, fun w => ?_⟩
      · change x' (e (ι2 (ι1 v))) = e (ι2 (ι1 (x v)))
        rw [(hc_app _).1, h2.1, h1.2.2.1, hfx_eq]
      · change oL x' (e (ι2 (ι1 v))) = oL x v
        rw [(hc_oL _).1, h2.2.1, h1.2.2.2.1]
      · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ x.SameCycle v w
        rw [(hc_sc _ _).1, h2.2.2 (ι1 w)]
        by_cases hwu : w = u
        · subst hwu
          constructor
          · intro hsc
            exact absurd hsc.symm h1.2.2.2.2.1
          · intro hsc
            exact absurd hsc.symm hv
        · rw [← hf1_ne w hwu, ← hf_eq]
          exact (hf1_p v).2.2.2.2.2 w
    · intro v hv
      have h1 := hz1_s v hv
      have h2 := hz2_s (ι1 v) h1.1
      refine ⟨?_, ?_⟩
      · change z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)))
        exact (hc_sc _ _).2.2.mpr h2.1
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2, hoLz1_u]; omega
    · intro v hv
      have h1 := hz1_n v hv
      have h2 := hz2_n (ι1 v) h1.1
      refine ⟨?_, ?_, fun w => ?_⟩
      · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)))
        rw [(hc_sc _ _).2.2]; exact h2.1
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2.1, h1.2.1]
      · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).2.2, h2.2.2 (ι1 w), h1.2.2 w]

private lemma r31p_subdiv_x_any_y2_diff_iter {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hxu : x u ≠ u) (hz_diff : ¬ z.SameCycle u (x u)) (t : ℕ) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * t))) (ι : Fin d ↪ Fin (d + 2 * t))
      (f_map : Fin d → Fin (d + 2 * t)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate t 2 ∧
      fullCycleType y' = fullCycleType y + Multiset.replicate t 2 ∧
      fullCycleType z' + {oL z u, oL z (x u)} = fullCycleType z + {oL z u + t, oL z (x u) + t} ∧
      ¬ z'.SameCycle (ι u) (ι (x u)) ∧
      oL z' (ι u) = oL z u + t ∧ oL z' (ι (x u)) = oL z (x u) + t ∧
      (∀ v : Fin d, oL y' (ι v) = oL y v ∧
        (∀ w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w)) ∧
      (∀ v : Fin d, x.SameCycle u v →
        oL x' (f_map v) = oL x u ∧ x'.SameCycle (f_map u) (f_map v) ∧ z'.SameCycle (ι v) (f_map v)) ∧
      (∀ v : Fin d, ¬ x.SameCycle u v → x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, z.SameCycle u v → z'.SameCycle (ι u) (ι v) ∧ oL z' (ι v) = oL z u + t) ∧
      (∀ v : Fin d, z.SameCycle (x u) v → z'.SameCycle (ι (x u)) (ι v) ∧ oL z' (ι v) = oL z (x u) + t) ∧
      (∀ v : Fin d, ¬ z.SameCycle u v → ¬ z.SameCycle (x u) v →
        ¬ z'.SameCycle (ι u) (ι v) ∧ ¬ z'.SameCycle (ι (x u)) (ι v) ∧
        oL z' (ι v) = oL z v ∧ (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) := by
  induction t generalizing d x y z u with
  | zero =>
    refine ⟨x, y, z, Function.Embedding.refl _, id, hxyz, htr, by simp, by simp, by simp,
      hz_diff, by simp, by simp,
      fun _ => ⟨rfl, fun _ => Iff.rfl⟩,
      fun v hv => ⟨(oL_of_sameCycle hv).symm, hv, SameCycle.refl _ _⟩,
      fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl⟩,
      fun v hv => ⟨hv, by simp [oL_of_sameCycle hv]⟩,
      fun v hv => ⟨hv, by simp [oL_of_sameCycle hv]⟩,
      fun _ h1 h2 => ⟨h1, h2, rfl, fun _ => Iff.rfl⟩⟩
  | succ t ih =>
    rcases r31p_subdiv_x_any_y2_step hxyz htr u hxu with
      ⟨x1, y1, z1, ι1, f1, a1, b1, hxyz1, htr1, hx1_u, _, ha1_ne, hfx1, hfy1, hy1_p,
        hf1_p, hf1_u, hf1_ne, hz1_ub, hz1_xua, _, hdiff1⟩
    rcases hdiff1 hz_diff with
      ⟨hfz1, hns1_uxu, hns1_ua, hoLz1_u, hoLz1_xu, hoLz1_a, hz1_su, hz1_sxu, hz1_n⟩
    have hx1_u_ne : x1 (ι1 u) ≠ ι1 u := by rw [hx1_u]; exact ha1_ne
    have hz1_diff_u : ¬ z1.SameCycle (ι1 u) (x1 (ι1 u)) := by rw [hx1_u]; exact hns1_ua
    rcases ih hxyz1 htr1 (ι1 u) hx1_u_ne hz1_diff_u with
      ⟨x2, y2, z2, ι2, _, hxyz2, htr2, hfx2, hfy2, hfz2, hns2_ux, hoLz2_u, hoLz2_a,
        hy2_p, _, hx2_n, hz2_su, hz2_sa, hz2_n⟩
    rw [hx1_u] at hfz2 hns2_ux hoLz2_a hz2_sa hz2_n
    have hdim : (d + 2) + 2 * t = d + 2 * (t + 1) := by omega
    let e := finCongr hdim
    rcases r31p_finCongr_props hdim x2 y2 z2 with
      ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
    let x' := e.permCongr x2
    let y' := e.permCongr y2
    let z' := e.permCongr z2
    let ι : Fin d ↪ Fin (d + 2 * (t + 1)) := (ι1.trans ι2).trans e.toEmbedding
    let f_map : Fin d → Fin (d + 2 * (t + 1)) := fun v => e (ι2 (f1 v))
    have hfx' : fullCycleType x' = fullCycleType x + Multiset.replicate (t + 1) 2 := by
      rw [hc_fx, hfx2, hfx1, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfy' : fullCycleType y' = fullCycleType y + Multiset.replicate (t + 1) 2 := by
      rw [hc_fy, hfy2, hfy1, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfz' : fullCycleType z' + {oL z u, oL z (x u)} =
        fullCycleType z + {oL z u + (t + 1), oL z (x u) + (t + 1)} := by
      rw [hc_fz]
      rw [hoLz1_u, hoLz1_a] at hfz2
      have hsum : (fullCycleType z2 + {oL z u, oL z (x u)}) + {oL z u + 1, oL z (x u) + 1} =
          (fullCycleType z + {oL z u + (t + 1), oL z (x u) + (t + 1)}) +
            {oL z u + 1, oL z (x u) + 1} := by
        calc (fullCycleType z2 + {oL z u, oL z (x u)}) + {oL z u + 1, oL z (x u) + 1}
            = (fullCycleType z2 + {oL z u + 1, oL z (x u) + 1}) + {oL z u, oL z (x u)} := by ac_rfl
          _ = (fullCycleType z1 + {oL z u + 1 + t, oL z (x u) + 1 + t}) +
                {oL z u, oL z (x u)} := by rw [hfz2]
          _ = (fullCycleType z1 + {oL z u, oL z (x u)}) +
                {oL z u + 1 + t, oL z (x u) + 1 + t} := by ac_rfl
          _ = (fullCycleType z + {oL z u + 1, oL z (x u) + 1}) +
                {oL z u + 1 + t, oL z (x u) + 1 + t} := by rw [hfz1]
          _ = (fullCycleType z + {oL z u + (t + 1), oL z (x u) + (t + 1)}) +
                {oL z u + 1, oL z (x u) + 1} := by
                rw [show oL z u + (t + 1) = oL z u + 1 + t by omega,
                  show oL z (x u) + (t + 1) = oL z (x u) + 1 + t by omega]; ac_rfl
      exact add_right_cancel hsum
    have hz2_axu : z2.SameCycle (ι2 a1) (ι2 (ι1 (x u))) := (hz2_sa (ι1 (x u)) hz1_xua.symm).1
    refine ⟨x', y', z', ι, f_map, hc_xyz hxyz2, hc_tr htr2, hfx', hfy', hfz',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 (x u))))
      rw [(hc_sc _ _).2.2]
      exact fun h => hns2_ux (h.trans hz2_axu.symm)
    · change oL z' (e (ι2 (ι1 u))) = _
      rw [(hc_oL _).2.2, hoLz2_u, hoLz1_u]; omega
    · change oL z' (e (ι2 (ι1 (x u)))) = _
      rw [(hc_oL _).2.2, ← oL_of_sameCycle hz2_axu, hoLz2_a, hoLz1_a]; omega
    · intro v
      refine ⟨?_, fun w => ?_⟩
      · change oL y' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.1, (hy2_p (ι1 v)).1, (hy1_p v).1]
      · change y'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).2.1, (hy2_p (ι1 v)).2 (ι1 w), (hy1_p v).2 w]
    · intro v hv
      have h1 := hf1_p v
      have h2 := hx2_n (f1 v) h1.2.2.2.2.1
      have h2u := hx2_n (f1 u) (hf1_p u).2.2.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · change oL x' (e (ι2 (f1 v))) = oL x u
        rw [(hc_oL _).1, h2.2.1, h1.2.2.2.1, ← oL_of_sameCycle hv]
      · change x'.SameCycle (e (ι2 (f1 u))) (e (ι2 (f1 v)))
        rw [(hc_sc _ _).1, h2u.2.2 (f1 v), (hf1_p u).2.2.2.2.2 v]
        exact hv
      · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (f1 v)))
        rw [(hc_sc _ _).2.2]
        by_cases hvu : v = u
        · subst hvu
          rw [hf1_u]
          exact (hz2_su b1 hz1_ub).1
        · rw [hf1_ne v hvu]
    · intro v hv
      have hne : v ≠ u := fun h => hv (h ▸ SameCycle.refl x u)
      have hne_x : x v ≠ u := fun h => hv (h ▸ ⟨-1, by rw [zpow_neg_one]; exact (Perm.inv_eq_iff_eq).mpr rfl⟩)
      have hf_eq : f1 v = ι1 v := hf1_ne v hne
      have hfx_eq : f1 (x v) = ι1 (x v) := hf1_ne (x v) hne_x
      have h1 := hf1_p v
      rw [hf_eq] at h1
      have h2 := hx2_n (ι1 v) h1.2.2.2.2.1
      refine ⟨?_, ?_, fun w => ?_⟩
      · change x' (e (ι2 (ι1 v))) = e (ι2 (ι1 (x v)))
        rw [(hc_app _).1, h2.1, h1.2.2.1, hfx_eq]
      · change oL x' (e (ι2 (ι1 v))) = oL x v
        rw [(hc_oL _).1, h2.2.1, h1.2.2.2.1]
      · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ x.SameCycle v w
        rw [(hc_sc _ _).1, h2.2.2 (ι1 w)]
        by_cases hwu : w = u
        · subst hwu
          constructor
          · intro hsc; exact absurd hsc.symm h1.2.2.2.2.1
          · intro hsc; exact absurd hsc.symm hv
        · rw [← hf1_ne w hwu, ← hf_eq]
          exact (hf1_p v).2.2.2.2.2 w
    · intro v hv
      have h1 := hz1_su v hv
      have h2 := hz2_su (ι1 v) h1.1
      refine ⟨?_, ?_⟩
      · change z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)))
        exact (hc_sc _ _).2.2.mpr h2.1
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2, hoLz1_u]; omega
    · intro v hv
      have h1 := hz1_sxu v hv
      have h2 := hz2_sa (ι1 v) (hz1_xua.symm.trans h1.1)
      refine ⟨?_, ?_⟩
      · change z'.SameCycle (e (ι2 (ι1 (x u)))) (e (ι2 (ι1 v)))
        exact (hc_sc _ _).2.2.mpr (hz2_axu.symm.trans h2.1)
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2, hoLz1_a]; omega
    · intro v hnu hnxu
      have h1 := hz1_n v hnu hnxu
      have h1na : ¬ z1.SameCycle a1 (ι1 v) := fun h => h1.2.1 (hz1_xua.trans h)
      have h2 := hz2_n (ι1 v) h1.1 h1na
      refine ⟨?_, ?_, ?_, fun w => ?_⟩
      · change ¬ z'.SameCycle (e (ι2 (ι1 u))) (e (ι2 (ι1 v)))
        rw [(hc_sc _ _).2.2]; exact h2.1
      · change ¬ z'.SameCycle (e (ι2 (ι1 (x u)))) (e (ι2 (ι1 v)))
        rw [(hc_sc _ _).2.2]
        exact fun h => h2.2.1 (hz2_axu.trans h)
      · change oL z' (e (ι2 (ι1 v))) = _
        rw [(hc_oL _).2.2, h2.2.2.1, h1.2.2.1]
      · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
        rw [(hc_sc _ _).2.2, h2.2.2.2 (ι1 w), h1.2.2.2 w]

-- ============================================================================
-- Section 6: Base Constellations T4 and H1(h, s)
-- ============================================================================

private lemma r31p_base_T4 :
    ∃ x y z : Perm (Fin 4),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {2, 2} ∧ fullCycleType y = {4} ∧ fullCycleType z = {4} ∧
      x 0 = z (z 0) ∧ x 0 ≠ 0 ∧ x (x 0) = 0 := by
  let x : Perm (Fin 4) := Equiv.addRight (2 : Fin 4)
  let y : Perm (Fin 4) := Equiv.addRight (1 : Fin 4)
  let z : Perm (Fin 4) := Equiv.addRight (1 : Fin 4)
  have hxyz : x * y * z = 1 := by
    ext i
    fin_cases i <;> decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    intro i j
    have hz_mem : z ∈ Subgroup.closure ({y, z} : Set (Perm (Fin 4))) :=
      Subgroup.subset_closure (by simp)
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨z, hz_mem, by decide⟩
    · exact ⟨z ^ 2, Subgroup.pow_mem _ hz_mem 2, by decide⟩
    · exact ⟨z ^ 3, Subgroup.pow_mem _ hz_mem 3, by decide⟩
    · exact ⟨z ^ 3, Subgroup.pow_mem _ hz_mem 3, by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨z, hz_mem, by decide⟩
    · exact ⟨z ^ 2, Subgroup.pow_mem _ hz_mem 2, by decide⟩
    · exact ⟨z ^ 2, Subgroup.pow_mem _ hz_mem 2, by decide⟩
    · exact ⟨z ^ 3, Subgroup.pow_mem _ hz_mem 3, by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨z, hz_mem, by decide⟩
    · exact ⟨z, hz_mem, by decide⟩
    · exact ⟨z ^ 2, Subgroup.pow_mem _ hz_mem 2, by decide⟩
    · exact ⟨z ^ 3, Subgroup.pow_mem _ hz_mem 3, by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hoLx : ∀ i : Fin 4, oL x i = 2 := by
    intro i
    have hval : ∀ n : ℕ, ((x ^ n) i).val = (i.val + 2 * n) % 4 := by
      intro n
      induction n with
      | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        change (((x ^ n) i).val + 2) % 4 = (i.val + 2 * (n + 1)) % 4
        rw [ih]; omega
    have hper : (x ^ 2) i = i := Fin.ext (by rw [hval]; omega)
    exact (r31p_oL_eq_of_period x i 2 (by omega) hper (by
      intro a b ha hb hab
      have hv := congrArg Fin.val hab
      rw [hval a, hval b] at hv
      omega)).1
  have hoLz : ∀ i : Fin 4, oL z i = 4 := by
    intro i
    have hval : ∀ n : ℕ, ((z ^ n) i).val = (i.val + n) % 4 := by
      intro n
      induction n with
      | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        change (((z ^ n) i).val + 1) % 4 = (i.val + (n + 1)) % 4
        rw [ih]; omega
    have hper : (z ^ 4) i = i := Fin.ext (by rw [hval]; omega)
    exact (r31p_oL_eq_of_period z i 4 (by omega) hper (by
      intro a b ha hb hab
      have hv := congrArg Fin.val hab
      rw [hval a, hval b] at hv
      omega)).1
  have hfx : fullCycleType x = {2, 2} := by
    have h := r31p_fullCycleType_eq_replicate_of_all_oL (d := 4) (k := 2) (c := 2)
      (by omega) (by omega) hoLx
    simpa [Multiset.replicate_succ] using h
  have hfz : fullCycleType z = {4} := by
    simpa using r31p_fullCycleType_eq_replicate_of_all_oL (d := 4) (k := 4) (c := 1)
      (by omega) (by omega) hoLz
  exact ⟨x, y, z, hxyz, htr, hfx, hfz, hfz, by decide, by decide, by decide⟩

private lemma r31p_base_H1_s0 (h : ℕ) (hh : 1 ≤ h) :
    ∃ (x y z : Perm (Fin (4 * h))) (u₀ : Fin (4 * h)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = Multiset.replicate (2 * h) 2 ∧
      fullCycleType y = {4 * h} ∧ fullCycleType z = {4 * h} ∧
      x u₀ = z (z u₀) ∧ x u₀ ≠ u₀ ∧ x (x u₀) = u₀ := by
  induction h with
  | zero => omega
  | succ h' ih =>
    by_cases hh0 : h' = 0
    · subst hh0
      rcases r31p_base_T4 with ⟨x, y, z, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨x, y, z, 0, h1, h2, by simpa [Multiset.replicate_succ] using h3, h4, h5, h6, h7, h8⟩
    · rcases ih (by omega) with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hxz1, hne1, hxx1⟩
      rcases r31p_base_T4 with ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, _, _, _⟩
      let p1 := z1⁻¹ u1
      have hglue := r31p_permSum_glue_yz hxyz1 hxyz2 htr1 htr2 p1 0
      let i1 : Fin (4 * h' + 4) := finSumFinEquiv (Sum.inl p1)
      let i2 : Fin (4 * h' + 4) := finSumFinEquiv (Sum.inr (0 : Fin 4))
      let x' := permSum x1 x2
      let y' := permSum y1 y2 * swap i1 i2
      let z' := swap i1 i2 * permSum z1 z2
      have hfx' : fullCycleType x' = Multiset.replicate (2 * (h' + 1)) 2 := by
        rw [permSum_fullCycleType, hfx1, hfx2, show 2 * (h' + 1) = 2 * h' + 2 by omega,
          Multiset.replicate_add]
        simp [Multiset.replicate_succ]
      have hny : ¬ (permSum y1 y2).SameCycle i1 i2 := permSum_not_sameCycle_lr y1 y2 p1 0
      have hnz : ¬ (permSum z1 z2).SameCycle i1 i2 := permSum_not_sameCycle_lr z1 z2 p1 0
      have hoLy1 : oL y1 p1 = 4 * h' := oL_eq_of_fullCycleType_singleton hfy1 p1
      have hoLy2 : oL y2 0 = 4 := oL_eq_of_fullCycleType_singleton hfy2 0
      have hoLz1 : oL z1 p1 = 4 * h' := oL_eq_of_fullCycleType_singleton hfz1 p1
      have hoLz2 : oL z2 0 = 4 := oL_eq_of_fullCycleType_singleton hfz2 0
      have hfy' : fullCycleType y' = {4 * (h' + 1)} := by
        have h := fullCycleType_mul_swap (permSum y1 y2) hny
        rw [permSum_fullCycleType, hfy1, hfy2, permSum_oL_inl, permSum_oL_inr, hoLy1, hoLy2] at h
        have hp : ({4 * h', 4} : Multiset ℕ) = {4 * h'} + {4} := rfl
        rw [hp] at h
        have hres := add_right_cancel (by simpa [add_assoc, add_comm, add_left_comm] using h :
          fullCycleType y' + ({4 * h'} + {4}) = {4 * h' + 4} + ({4 * h'} + {4}))
        exact hres.trans (congrArg (fun n => ({n} : Multiset ℕ)) (by omega))
      have hfz' : fullCycleType z' = {4 * (h' + 1)} := by
        have h := fullCycleType_swap_mul (permSum z1 z2) hnz
        rw [permSum_fullCycleType, hfz1, hfz2, permSum_oL_inl, permSum_oL_inr, hoLz1, hoLz2] at h
        have hp : ({4 * h', 4} : Multiset ℕ) = {4 * h'} + {4} := rfl
        rw [hp] at h
        have hres := add_right_cancel (by simpa [add_assoc, add_comm, add_left_comm] using h :
          fullCycleType z' + ({4 * h'} + {4}) = {4 * h' + 4} + ({4 * h'} + {4}))
        exact hres.trans (congrArg (fun n => ({n} : Multiset ℕ)) (by omega))
      obtain ⟨_, hz_inj, _⟩ := r31p_pow_inj_and_period z1 u1
      have hoLz1_u : oL z1 u1 = 4 * h' := oL_eq_of_fullCycleType_singleton hfz1 u1
      have hne_z1 : z1 u1 ≠ p1 := by
        intro heq
        have h2 : (z1 ^ 2) u1 = u1 := by
          rw [pow_two, Perm.mul_apply, heq, perm_apply_inv]
        have := hz_inj 2 0 (by omega) (by omega) (by simpa using h2)
        omega
      have hne_z2 : z1 (z1 u1) ≠ p1 := by
        intro heq
        have h3 : (z1 ^ 3) u1 = u1 := by
          rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ', Perm.mul_apply,
            pow_two, Perm.mul_apply, heq, perm_apply_inv]
        have := hz_inj 3 0 (by omega) (by omega) (by simpa using h3)
        omega
      let u' : Fin (4 * h' + 4) := finSumFinEquiv (Sum.inl u1)
      have hz'1 : z' u' = finSumFinEquiv (Sum.inl (z1 u1)) := by
        change swap i1 i2 (permSum z1 z2 u') = _
        rw [permSum_inl]
        exact swap_apply_of_ne_of_ne
          (fun h => hne_z1 (Sum.inl.inj (finSumFinEquiv.injective h)))
          (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
      have hz'2 : z' (z' u') = finSumFinEquiv (Sum.inl (z1 (z1 u1))) := by
        rw [hz'1]
        change swap i1 i2 (permSum z1 z2 (finSumFinEquiv (Sum.inl (z1 u1)))) = _
        rw [permSum_inl]
        exact swap_apply_of_ne_of_ne
          (fun h => hne_z2 (Sum.inl.inj (finSumFinEquiv.injective h)))
          (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
      have hx'u : x' u' = finSumFinEquiv (Sum.inl (x1 u1)) := permSum_inl x1 x2 u1
      have hdim : 4 * h' + 4 = 4 * (h' + 1) := by omega
      let e := finCongr hdim
      rcases r31p_finCongr_props hdim x' y' z' with
        ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, _, _⟩
      refine ⟨e.permCongr x', e.permCongr y', e.permCongr z', e u',
        hc_xyz hglue.1, hc_tr hglue.2, by rw [hc_fx, hfx'], by rw [hc_fy, hfy'],
        by rw [hc_fz, hfz'], ?_, ?_, ?_⟩
      · rw [(hc_app u').1, (hc_app u').2.2, (hc_app (z' u')).2.2, hz'2, hx'u, hxz1]
      · rw [(hc_app u').1]
        intro h
        exact hne1 (Sum.inl.inj (finSumFinEquiv.injective (by rw [← hx'u]; exact e.injective h)))
      · rw [(hc_app u').1, (hc_app (x' u')).1, hx'u, permSum_inl, hxx1]

private lemma r31p_base_H1 (h s : ℕ) (hh : 1 ≤ h) :
    ∃ (x y z : Perm (Fin (4 * h + s))) (u₀ : Fin (4 * h + s)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = Multiset.replicate (2 * h) 2 + Multiset.replicate s 1 ∧
      fullCycleType y = {4 * h + s} ∧ fullCycleType z = {4 * h + s} ∧
      x u₀ = z (z u₀) ∧ x u₀ ≠ u₀ ∧ x (x u₀) = u₀ := by
  induction s with
  | zero =>
    rcases r31p_base_H1_s0 h hh with ⟨x, y, z, u0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨x, y, z, u0, h1, h2, by simpa using h3, by simpa using h4, by simpa using h5, h6, h7, h8⟩
  | succ s ih =>
    rcases ih with ⟨x, y, z, u0, hxyz, htr, hfx, hfy, hfz, hxz, hne, hxx⟩
    let p := z⁻¹ u0
    have hl := lift_opA hxyz htr p
    let t := swap p.succ (0 : Fin (4 * h + s + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    rcases hl with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, _⟩
    have hoLy : oL y p = 4 * h + s := oL_eq_of_fullCycleType_singleton hfy p
    have hoLz : oL z p = 4 * h + s := oL_eq_of_fullCycleType_singleton hfz p
    have hoLz_u : oL z u0 = 4 * h + s := oL_eq_of_fullCycleType_singleton hfz u0
    have hfx'' : fullCycleType x' = Multiset.replicate (2 * h) 2 + Multiset.replicate (s + 1) 1 := by
      rw [hfx', hfx, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfy'' : fullCycleType y' = {4 * h + (s + 1)} := by
      rw [hoLy, hfy] at hfy'
      have hres := add_right_cancel (by simpa [add_comm] using hfy' :
        fullCycleType y' + {4 * h + s} = {4 * h + s + 1} + {4 * h + s})
      exact hres.trans (congrArg (fun n => ({n} : Multiset ℕ)) (by omega))
    have hfz'' : fullCycleType z' = {4 * h + (s + 1)} := by
      rw [hoLz, hfz] at hfz'
      have hres := add_right_cancel (by simpa [add_comm] using hfz' :
        fullCycleType z' + {4 * h + s} = {4 * h + s + 1} + {4 * h + s})
      exact hres.trans (congrArg (fun n => ({n} : Multiset ℕ)) (by omega))
    obtain ⟨_, hz_inj, _⟩ := r31p_pow_inj_and_period z u0
    have hne0 : u0 ≠ p := by
      intro heq
      have h1 : (z ^ 1) u0 = u0 := by
        rw [pow_one]
        conv_lhs => rw [heq]
        exact perm_apply_inv z u0
      have := hz_inj 1 0 (by omega) (by omega) (by simpa using h1)
      omega
    have hne1 : z u0 ≠ p := by
      intro heq
      have h2 : (z ^ 2) u0 = u0 := by rw [pow_two, Perm.mul_apply, heq, perm_apply_inv]
      have := hz_inj 2 0 (by omega) (by omega) (by simpa using h2)
      omega
    have hne2 : z (z u0) ≠ p := by
      intro heq
      have h3 : (z ^ 3) u0 = u0 := by
        rw [show (3 : ℕ) = 2 + 1 by omega, pow_succ', Perm.mul_apply,
          pow_two, Perm.mul_apply, heq, perm_apply_inv]
      have := hz_inj 3 0 (by omega) (by omega) (by simpa using h3)
      omega
    have ht_fix : ∀ v : Fin (4 * h + s), v ≠ p → t v.succ = v.succ := fun v hv =>
      swap_apply_of_ne_of_ne (fun h => hv (Fin.succ_injective _ h)) (Fin.succ_ne_zero v)
    have hx'u : x' u0.succ = (x u0).succ := by
      change t (ext0 x (t u0.succ)) = (x u0).succ
      rw [ht_fix u0 hne0, ext0_succ, ht_fix (x u0) (by rw [hxz]; exact hne2)]
    have hxx'u : x' (x' u0.succ) = u0.succ := by
      rw [hx'u]
      change t (ext0 x (t (x u0).succ)) = u0.succ
      rw [ht_fix (x u0) (by rw [hxz]; exact hne2), ext0_succ, hxx, ht_fix u0 hne0]
    have hz'1 : z' u0.succ = (z u0).succ := by
      change ext0 z (t u0.succ) = (z u0).succ
      rw [ht_fix u0 hne0, ext0_succ]
    have hz'2 : z' (z' u0.succ) = (z (z u0)).succ := by
      rw [hz'1]
      change ext0 z (t (z u0).succ) = (z (z u0)).succ
      rw [ht_fix (z u0) hne1, ext0_succ]
    refine ⟨x', y', z', u0.succ, hxyz', htr', hfx'', hfy'', hfz'', ?_, ?_, hxx'u⟩
    · rw [hx'u, hz'2, hxz]
    · rw [hx'u]
      exact fun h => hne (Fin.succ_injective _ h)

-- ============================================================================
-- Section 7: Combinatorial Linear Path Weights
-- ============================================================================

private lemma r31p_max_alt_weights (caps : List ℕ) (hsort : caps.Pairwise (· ≥ ·)) :
    ∃ wmax : List ℕ,
      wmax.length = caps.length - 1 ∧
      (∀ i (hi : i < caps.length),
        (if 0 < i then wmax.getD (i - 1) 0 else 0) + wmax.getD i 0 ≤ caps[i]) ∧
      (∀ i (hi : i < caps.length), 0 < i →
        wmax.getD (i - 1) 0 + wmax.getD i 0 = caps[i]) := by
  induction caps with
  | nil =>
    exact ⟨[], rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨[], rfl, fun i hi => ?_, fun i hi hpos => ?_⟩
      · simp at hi; subst hi; simp
      · simp at hi; omega
    | cons b rest =>
      have hab : a ≥ b := (List.pairwise_cons.mp hsort).1 b (by simp)
      have hsort' : (b :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
      rcases ih hsort' with ⟨w', hw'_len, hw'_le, hw'_eq⟩
      have hw'0 : w'.getD 0 0 ≤ b := by
        have h := hw'_le 0 (by simp)
        simpa using h
      let w0 := b - w'.getD 0 0
      refine ⟨w0 :: w', by simp [hw'_len], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [lt_self_iff_false, ite_false, zero_add, List.getD_cons_zero,
            List.getElem_cons_zero]
          omega
        | succ j =>
          cases j with
          | zero =>
            simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, List.getD_cons_zero,
              List.getD_cons_succ, List.getElem_cons_succ, List.getElem_cons_zero]
            omega
          | succ k =>
            have hk : k + 1 < (b :: rest).length := by simp at hi ⊢; omega
            have h := hw'_eq (k + 1) hk (by omega)
            simp only [Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, List.getD_cons_succ,
              List.getElem_cons_succ]
            exact le_of_eq h
      · intro i hi hpos
        cases i with
        | zero => omega
        | succ j =>
          cases j with
          | zero =>
            simp only [Nat.add_sub_cancel, List.getD_cons_zero, List.getD_cons_succ,
              List.getElem_cons_succ, List.getElem_cons_zero]
            omega
          | succ k =>
            have hk : k + 1 < (b :: rest).length := by simp at hi ⊢; omega
            simpa [List.getD_cons_succ, List.getElem_cons_succ] using hw'_eq (k + 1) hk (by omega)

private lemma r31p_cap_list_sum (l : List ℕ) (s : ℕ) (hs : s ≤ l.sum) :
    ∃ l' : List ℕ, l'.length = l.length ∧ l'.sum = s ∧ ∀ i : ℕ, l'.getD i 0 ≤ l.getD i 0 := by
  induction l generalizing s with
  | nil =>
    simp at hs
    subst hs
    exact ⟨[], rfl, rfl, fun _ => le_rfl⟩
  | cons x xs ih =>
    simp only [List.sum_cons] at hs
    let take := min s x
    rcases ih (s - take) (by omega) with ⟨xs', hlen, hsum, hle⟩
    refine ⟨take :: xs', by simp [hlen], by simp [hsum]; omega, fun i => ?_⟩
    cases i with
    | zero => simp [take]
    | succ j => simpa [List.getD_cons_succ] using hle j

private lemma r31p_exists_linear_path_weights (caps : List ℕ) (hsort : caps.Pairwise (· ≥ ·))
    (b2 : ℕ) :
    ∃ (ws : List ℕ) (t0 : ℕ),
      ws.length = caps.length - 1 ∧
      ws.sum + t0 = b2 ∧
      (∀ i (hi : i < caps.length),
        (if h1 : 0 < i then ws.getD (i - 1) 0 else 0) + ws.getD i 0 ≤ caps[i]) ∧
      (t0 > 0 → ∀ i (hi : i < caps.length), 0 < i →
        ws.getD (i - 1) 0 + ws.getD i 0 = caps[i]) := by
  rcases r31p_max_alt_weights caps hsort with ⟨wmax, hlen, hle, heq⟩
  by_cases hb : wmax.sum ≤ b2
  · exact ⟨wmax, b2 - wmax.sum, hlen, by omega, hle, fun _ => heq⟩
  · rcases r31p_cap_list_sum wmax b2 (by omega) with ⟨ws, hslen, hssum, hsle⟩
    refine ⟨ws, 0, hslen.trans hlen, by omega, ?_, fun ht0 => by omega⟩
    intro i hi
    have h1 := hle i hi
    have h2 := hsle i
    split_ifs at h1 ⊢ with hpos
    · have h3 := hsle (i - 1)
      omega
    · omega

-- ============================================================================
-- Section 8: Linear-Path H1 Solver and H2 (r3 = 0) Solver
-- ============================================================================

private lemma r31p_mem_range_of_sameCycle_oL_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {p : Perm α} {p' : Perm β} (ι : α ↪ β) (u : α)
    (hoL : oL p' (ι u) = oL p u)
    (hpres : ∀ v : α, p.SameCycle u v → p'.SameCycle (ι u) (ι v))
    {w : β} (hw : p'.SameCycle (ι u) w) :
    ∃ v : α, p.SameCycle u v ∧ ι v = w := by
  classical
  have hsub : (orbSet p u).image ι ⊆ orbSet p' (ι u) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact mem_orbSet.mpr (hpres v (mem_orbSet.mp hv))
  have hcard : (orbSet p' (ι u)).card ≤ ((orbSet p u).image ι).card := by
    rw [Finset.card_image_of_injective _ ι.injective]
    exact le_of_eq hoL
  have heq : (orbSet p u).image ι = orbSet p' (ι u) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : w ∈ (orbSet p u).image ι := by
    rw [heq]; exact mem_orbSet.mpr hw
  rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
  exact ⟨v, mem_orbSet.mp hv, rfl⟩

private lemma r31p_sameCycle_of_two_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (hab : a ≠ b) (hpa : p a = b) (hpb : p b = a) (w : α) :
    p.SameCycle a w ↔ w = a ∨ w = b := by
  have hper : (p ^ 2) a = a := by rw [pow_two, Perm.mul_apply, hpa, hpb]
  have h := (r31p_oL_eq_of_period p a 2 (by omega) hper (by
    intro i j hi hj hij
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · omega
      · have hj1 : j = 1 := by omega
        subst hi0; subst hj1
        exact absurd (by simpa [hpa] using hij) hab
    · by_cases hj0 : j = 0
      · have hi1 : i = 1 := by omega
        subst hi1; subst hj0
        exact absurd (by simpa [hpa] using hij) hab.symm
      · omega)).2 w
  rw [h]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; left; rfl
    · have hi1 : i = 1 := by omega
      subst hi1; right; simpa using hpa
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, by simpa using hpa⟩

private lemma r31p_peel_u (L : List ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) (u : ℕ)
    (hu : u ≤ (L.map (fun x => (x - 1) / 2)).sum) :
    ∃ pairs : List (ℕ × ℕ),
      pairs.map (fun p => p.1 + 2 * p.2) = L ∧
      (pairs.map Prod.snd).sum = u ∧
      (∀ p ∈ pairs, 1 ≤ p.1) := by
  induction L generalizing u with
  | nil =>
    simp at hu
    subst hu
    exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x (by simp)
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    simp only [List.map_cons, List.sum_cons] at hu
    let take := min u ((x - 1) / 2)
    rcases ih hxs (u - take) (by omega) with ⟨rest, hmap, hsum, hrest⟩
    refine ⟨(x - 2 * take, take) :: rest, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hmap, List.cons.injEq, and_true]
      omega
    · simp only [List.map_cons, List.sum_cons, hsum]
      omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · omega
      · exact hrest p hp

private def r31p_ins_pair (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match l with
  | [] => [a]
  | h :: t => if a.1 ≥ h.1 then a :: h :: t else h :: r31p_ins_pair a t

private def r31p_sort_pairs (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match l with
  | [] => []
  | h :: t => r31p_ins_pair h (r31p_sort_pairs t)

private lemma r31p_ins_pair_perm (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (r31p_ins_pair a l).Perm (a :: l) := by
  induction l with
  | nil => simp [r31p_ins_pair]
  | cons h t ih =>
    dsimp only [r31p_ins_pair]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons h ih).trans (List.Perm.swap a h t)

private lemma r31p_ins_pair_pairwise (a : ℕ × ℕ) (l : List (ℕ × ℕ))
    (hl : l.Pairwise (fun p q => p.1 ≥ q.1)) :
    (r31p_ins_pair a l).Pairwise (fun p q => p.1 ≥ q.1) := by
  induction l with
  | nil => simp [r31p_ins_pair]
  | cons h t ih =>
    dsimp only [r31p_ins_pair]
    split_ifs with hah
    · rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, hl⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hqt
      · exact hah
      · have hhq := (List.pairwise_cons.mp hl).1 q hqt
        omega
    · rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, ih (List.pairwise_cons.mp hl).2⟩
      have hmem : q ∈ a :: t := (r31p_ins_pair_perm a t).subset hq
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hqt
      · omega
      · exact (List.pairwise_cons.mp hl).1 q hqt

private lemma r31p_sort_pairs_perm (l : List (ℕ × ℕ)) :
    (r31p_sort_pairs l).Perm l := by
  induction l with
  | nil => simp [r31p_sort_pairs]
  | cons h t ih =>
    exact (r31p_ins_pair_perm h (r31p_sort_pairs t)).trans (List.Perm.cons h ih)

private lemma r31p_sort_pairs_pairwise (l : List (ℕ × ℕ)) :
    (r31p_sort_pairs l).Pairwise (fun p q => p.1 ≥ q.1) := by
  induction l with
  | nil => simp [r31p_sort_pairs]
  | cons h t ih =>
    exact r31p_ins_pair_pairwise h (r31p_sort_pairs t) ih

private lemma r31p_filter_split_perm (l : List (ℕ × ℕ)) (hpos : ∀ p ∈ l, 1 ≤ p.1) :
    (l.filter (fun p => decide (2 ≤ p.1)) ++ l.filter (fun p => decide (p.1 = 1))).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a.1 := hpos a (by simp)
    have ht : ∀ p ∈ t, 1 ≤ p.1 := fun p hp => hpos p (by simp [hp])
    by_cases h2 : 2 ≤ a.1
    · have hne1 : a.1 ≠ 1 := by omega
      simp only [List.filter_cons, h2, decide_true, hne1, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons a (ih ht)
    · have heq1 : a.1 = 1 := by omega
      simp only [List.filter_cons, heq1]
      exact List.perm_middle.trans (List.Perm.cons a (ih ht))

private lemma r31p_peel_ones {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (u₀ : Fin d)
    (hL : 4 ≤ oL z u₀) (hxz : x u₀ = z (z u₀)) (hne : x u₀ ≠ u₀) (hxx : x (x u₀) = u₀)
    (hy_all : ∀ v : Fin d, z.SameCycle u₀ v → y.SameCycle u₀ v) (us : List ℕ) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * us.length + 2 * us.sum)))
      (u₀' : Fin (d + 2 * us.length + 2 * us.sum)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate (us.length + us.sum) 2 ∧
      fullCycleType y' + {oL y u₀} =
        fullCycleType y + {oL y u₀ + 2 * us.length + us.sum} + Multiset.replicate us.sum 1 ∧
      fullCycleType z' + {oL z u₀} =
        fullCycleType z + {oL z u₀ + us.length} + (us.map (fun u => 1 + 2 * u) : Multiset ℕ) ∧
      oL y' u₀' = oL y u₀ + 2 * us.length + us.sum ∧
      oL z' u₀' = oL z u₀ + us.length ∧
      x' u₀' = z' (z' u₀') ∧ x' u₀' ≠ u₀' ∧ x' (x' u₀') = u₀' ∧
      (∀ v : Fin (d + 2 * us.length + 2 * us.sum), z'.SameCycle u₀' v → y'.SameCycle u₀' v) := by
  induction us generalizing d x y z u₀ with
  | nil =>
    refine ⟨x, y, z, u₀, hxyz, htr, by simp, by simp, by simp, by simp; rfl, by simp; rfl,
      hxz, hne, hxx, hy_all⟩
  | cons u_cnt rest ih =>
    -- Step 1: peel a 1-cycle off u₀ via r31p_insert_x2_split_z_aux
    rcases r31p_insert_x2_split_z_aux hxyz htr u₀ 1 le_rfl (by omega)
      (by simpa using SameCycle.refl y u₀) with
      ⟨x1, y1, z1, ι1, a1, b1, hxyz1, htr1, hab1, _, _, hfx1, hfy1, hfz1, hns1, hoa1, hob1,
        hypa1, hypb1, hoya1, _, _, hzb1_arc, hx1_p, hy1_s, _, hz1_n, hcover1, _, hz1_c1⟩
    have hz1_bu : z1.SameCycle b1 (ι1 u₀) := by
      have h := hzb1_arc 0 (by omega) (by omega)
      simpa using h
    have hoLz1_u : oL z1 (ι1 u₀) = oL z u₀ + 1 := by
      rw [← oL_of_sameCycle hz1_bu, hob1]; omega
    have hns1_au : ¬ z1.SameCycle a1 (ι1 u₀) := fun h => hns1 (h.trans hz1_bu.symm)
    have hoLy1_u : oL y1 (ι1 u₀) = oL y u₀ + 2 := (hy1_s u₀ (SameCycle.refl y u₀)).2
    obtain ⟨_, hz_inj, _⟩ := r31p_pow_inj_and_period z u₀
    have hzu_ne : z u₀ ≠ u₀ := fun h => by
      have := hz_inj 1 0 (by omega) (by omega) (by simpa using h); omega
    have hzzu_ne : z (z u₀) ≠ u₀ := fun h => by
      have h2 : (z ^ 2) u₀ = u₀ := by simpa [pow_two, Perm.mul_apply] using h
      have := hz_inj 2 0 (by omega) (by omega) h2; omega
    have hz1_u : z1 (ι1 u₀) = ι1 (z u₀) := hz1_c1 rfl u₀ hzu_ne
    have hz1_zu : z1 (ι1 (z u₀)) = ι1 (z (z u₀)) := hz1_c1 rfl (z u₀) hzzu_ne
    have hx1_z1 : x1 (ι1 u₀) = z1 (z1 (ι1 u₀)) := by
      rw [hz1_u, hz1_zu, (hx1_p u₀).1, hxz]
    have hx1_ne : x1 (ι1 u₀) ≠ ι1 u₀ := by
      rw [(hx1_p u₀).1]; exact fun h => hne (ι1.injective h)
    have hx1_xx : x1 (x1 (ι1 u₀)) = ι1 u₀ := by
      rw [(hx1_p u₀).1, (hx1_p (x u₀)).1, hxx]
    have hy1_all : ∀ w : Fin (d + 2), z1.SameCycle (ι1 u₀) w → y1.SameCycle (ι1 u₀) w := by
      intro w hw
      rcases hcover1 w with rfl | rfl | ⟨v, rfl⟩
      · exact absurd hw.symm hns1_au
      · exact hypb1
      · have hzv : z.SameCycle u₀ v := by
          by_contra hnv
          exact (hz1_n v hnv).2.1 (hz1_bu.trans hw)
        exact (hy1_s v (hy_all v hzv)).1
    -- Step 2: glue E1 u_cnt times at a1
    rcases r31p_glue_E1_iter_aux hxyz1 htr1 a1 u_cnt with
      ⟨x2, y2, z2, ι2, hxyz2, htr2, hfx2, hfy2, hfz2, _, _, hx2_p, hy2_s, _, _, hz2_n⟩
    let u2 := ι2 (ι1 u₀)
    have hns1_azu : ¬ z1.SameCycle a1 (ι1 (z u₀)) := fun h =>
      hns1_au (h.trans (by rw [← hz1_u]; exact ⟨-1, by simp⟩))
    have hoLy2_u : oL y2 u2 = oL y u₀ + 2 + u_cnt := by
      rw [(hy2_s (ι1 u₀) hypa1.symm).2, hoya1]
    have hoLz2_u : oL z2 u2 = oL z u₀ + 1 := by
      rw [(hz2_n (ι1 u₀) hns1_au).2.1, hoLz1_u]
    have hx2_z2 : x2 u2 = z2 (z2 u2) := by
      rw [(hx2_p (ι1 u₀)).1, (hz2_n (ι1 u₀) hns1_au).2.2.2, hz1_u,
        (hz2_n (ι1 (z u₀)) hns1_azu).2.2.2, hz1_zu, hx1_z1, hz1_u, hz1_zu]
    have hx2_ne : x2 u2 ≠ u2 := by
      rw [(hx2_p (ι1 u₀)).1]; exact fun h => hx1_ne (ι2.injective h)
    have hx2_xx : x2 (x2 u2) = u2 := by
      rw [(hx2_p (ι1 u₀)).1, (hx2_p (x1 (ι1 u₀))).1, hx1_xx]
    have hy2_all : ∀ w : Fin (d + 2 + 2 * u_cnt), z2.SameCycle u2 w → y2.SameCycle u2 w := by
      intro w hw
      have hpres_z1 : ∀ v : Fin (d + 2), z1.SameCycle (ι1 u₀) v → z2.SameCycle u2 (ι2 v) :=
        fun v hv => ((hz2_n (ι1 u₀) hns1_au).2.2.1 v).mpr hv
      have hoL_eq : oL z2 (ι2 (ι1 u₀)) = oL z1 (ι1 u₀) := (hz2_n (ι1 u₀) hns1_au).2.1
      rcases r31p_mem_range_of_sameCycle_oL_eq ι2 (ι1 u₀) hoL_eq hpres_z1 hw with ⟨v, hv, rfl⟩
      have hyv : y1.SameCycle a1 v := hypa1.symm.trans (hy1_all v hv)
      exact (hy2_s (ι1 u₀) hypa1.symm).1.symm.trans (hy2_s v hyv).1
    -- Step 3: recurse on rest
    rcases ih hxyz2 htr2 u2 (by omega) hx2_z2 hx2_ne hx2_xx hy2_all with
      ⟨x3, y3, z3, u3, hxyz3, htr3, hfx3, hfy3, hfz3, hoLy3, hoLz3, hx3_z3, hx3_ne, hx3_xx, hy3_all⟩
    have hdim : (d + 2 + 2 * u_cnt) + 2 * rest.length + 2 * rest.sum =
        d + 2 * (u_cnt :: rest).length + 2 * (u_cnt :: rest).sum := by
      simp only [List.length_cons, List.sum_cons]; omega
    let e := finCongr hdim
    rcases r31p_finCongr_props hdim x3 y3 z3 with
      ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
    let x' := e.permCongr x3
    let y' := e.permCongr y3
    let z' := e.permCongr z3
    have hfx2_comb : fullCycleType x2 = fullCycleType x + Multiset.replicate (1 + u_cnt) 2 := by
      rw [hfx2, hfx1, add_comm 1 u_cnt, Multiset.replicate_succ, ← multiset_add_singleton]
      ac_rfl
    have hfx' : fullCycleType x' =
        fullCycleType x + Multiset.replicate ((u_cnt :: rest).length + (u_cnt :: rest).sum) 2 := by
      rw [hc_fx, hfx3, hfx2_comb, add_assoc, ← Multiset.replicate_add]
      congr 2
      simp only [List.length_cons, List.sum_cons]; omega
    have hfy2_comb : fullCycleType y2 + {oL y u₀} =
        fullCycleType y + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1 := by
      rw [hoya1] at hfy2
      have hsum : (fullCycleType y2 + {oL y u₀}) + {oL y u₀ + 2} =
          (fullCycleType y + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1) + {oL y u₀ + 2} := by
        calc (fullCycleType y2 + {oL y u₀}) + {oL y u₀ + 2}
            = (fullCycleType y2 + {oL y u₀ + 2}) + {oL y u₀} := by ac_rfl
          _ = (fullCycleType y1 + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1) + {oL y u₀} := by
                rw [hfy2]
          _ = (fullCycleType y1 + {oL y u₀}) + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1 := by ac_rfl
          _ = (fullCycleType y + {oL y u₀ + 2}) + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1 := by
                rw [hfy1]
          _ = (fullCycleType y + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1) + {oL y u₀ + 2} := by ac_rfl
      exact add_right_cancel hsum
    have hfy' : fullCycleType y' + {oL y u₀} =
        fullCycleType y + {oL y u₀ + 2 * (u_cnt :: rest).length + (u_cnt :: rest).sum} +
          Multiset.replicate (u_cnt :: rest).sum 1 := by
      rw [hc_fy]
      rw [hoLy2_u] at hfy3
      have hsum : (fullCycleType y3 + {oL y u₀}) + {oL y u₀ + 2 + u_cnt} =
          (fullCycleType y + {oL y u₀ + 2 * (u_cnt :: rest).length + (u_cnt :: rest).sum} +
            Multiset.replicate (u_cnt :: rest).sum 1) + {oL y u₀ + 2 + u_cnt} := by
        calc (fullCycleType y3 + {oL y u₀}) + {oL y u₀ + 2 + u_cnt}
            = (fullCycleType y3 + {oL y u₀ + 2 + u_cnt}) + {oL y u₀} := by ac_rfl
          _ = (fullCycleType y2 + {oL y u₀ + 2 + u_cnt + 2 * rest.length + rest.sum} +
                Multiset.replicate rest.sum 1) + {oL y u₀} := by rw [hfy3]
          _ = (fullCycleType y2 + {oL y u₀}) +
                {oL y u₀ + 2 + u_cnt + 2 * rest.length + rest.sum} + Multiset.replicate rest.sum 1 := by ac_rfl
          _ = (fullCycleType y + {oL y u₀ + 2 + u_cnt} + Multiset.replicate u_cnt 1) +
                {oL y u₀ + 2 + u_cnt + 2 * rest.length + rest.sum} + Multiset.replicate rest.sum 1 := by
                rw [hfy2_comb]
          _ = (fullCycleType y + {oL y u₀ + 2 * (u_cnt :: rest).length + (u_cnt :: rest).sum} +
                Multiset.replicate (u_cnt :: rest).sum 1) + {oL y u₀ + 2 + u_cnt} := by
                have h1 : oL y u₀ + 2 + u_cnt + 2 * rest.length + rest.sum =
                    oL y u₀ + 2 * (u_cnt :: rest).length + (u_cnt :: rest).sum := by
                  simp only [List.length_cons, List.sum_cons]; omega
                have h2 : Multiset.replicate (u_cnt :: rest).sum 1 =
                    Multiset.replicate u_cnt 1 + Multiset.replicate rest.sum 1 := by
                  rw [List.sum_cons, Multiset.replicate_add]
                rw [h1, h2]; ac_rfl
      exact add_right_cancel hsum
    have hfz2_comb : fullCycleType z2 + {oL z u₀} =
        fullCycleType z + {oL z u₀ + 1} + {1 + 2 * u_cnt} := by
      rw [hoa1] at hfz2
      rw [show oL z u₀ + 2 - 1 = oL z u₀ + 1 by omega] at hfz1
      have hp1 : ({1, oL z u₀ + 1} : Multiset ℕ) = {1} + {oL z u₀ + 1} := rfl
      rw [hp1] at hfz1
      have hsum : (fullCycleType z2 + {oL z u₀}) + {1} =
          (fullCycleType z + {oL z u₀ + 1} + {1 + 2 * u_cnt}) + {1} := by
        calc (fullCycleType z2 + {oL z u₀}) + {1}
            = (fullCycleType z2 + {1}) + {oL z u₀} := by ac_rfl
          _ = (fullCycleType z1 + {1 + 2 * u_cnt}) + {oL z u₀} := by rw [hfz2]
          _ = (fullCycleType z1 + {oL z u₀}) + {1 + 2 * u_cnt} := by ac_rfl
          _ = (fullCycleType z + ({1} + {oL z u₀ + 1})) + {1 + 2 * u_cnt} := by rw [hfz1]
          _ = (fullCycleType z + {oL z u₀ + 1} + {1 + 2 * u_cnt}) + {1} := by ac_rfl
      exact add_right_cancel hsum
    have hfz' : fullCycleType z' + {oL z u₀} =
        fullCycleType z + {oL z u₀ + (u_cnt :: rest).length} +
          (((u_cnt :: rest).map (fun u => 1 + 2 * u) : List ℕ) : Multiset ℕ) := by
      rw [hc_fz]
      rw [hoLz2_u] at hfz3
      have hsum : (fullCycleType z3 + {oL z u₀}) + {oL z u₀ + 1} =
          (fullCycleType z + {oL z u₀ + (u_cnt :: rest).length} +
            (((u_cnt :: rest).map (fun u => 1 + 2 * u) : List ℕ) : Multiset ℕ)) + {oL z u₀ + 1} := by
        calc (fullCycleType z3 + {oL z u₀}) + {oL z u₀ + 1}
            = (fullCycleType z3 + {oL z u₀ + 1}) + {oL z u₀} := by ac_rfl
          _ = (fullCycleType z2 + {oL z u₀ + 1 + rest.length} +
                (rest.map (fun u => 1 + 2 * u) : Multiset ℕ)) + {oL z u₀} := by rw [hfz3]
          _ = (fullCycleType z2 + {oL z u₀}) + {oL z u₀ + 1 + rest.length} +
                (rest.map (fun u => 1 + 2 * u) : Multiset ℕ) := by ac_rfl
          _ = (fullCycleType z + {oL z u₀ + 1} + {1 + 2 * u_cnt}) + {oL z u₀ + 1 + rest.length} +
                (rest.map (fun u => 1 + 2 * u) : Multiset ℕ) := by rw [hfz2_comb]
          _ = (fullCycleType z + {oL z u₀ + (u_cnt :: rest).length} +
                (((u_cnt :: rest).map (fun u => 1 + 2 * u) : List ℕ) : Multiset ℕ)) + {oL z u₀ + 1} := by
                have h1 : oL z u₀ + 1 + rest.length = oL z u₀ + (u_cnt :: rest).length := by
                  simp only [List.length_cons]; omega
                have h2 : (((u_cnt :: rest).map (fun u => 1 + 2 * u) : List ℕ) : Multiset ℕ) =
                    (rest.map (fun u => 1 + 2 * u) : Multiset ℕ) + {1 + 2 * u_cnt} := by
                  rw [List.map_cons, multiset_coe_cons_eq, ← multiset_add_singleton]
                rw [h1, h2]; ac_rfl
      exact add_right_cancel hsum
    refine ⟨x', y', z', e u3, hc_xyz hxyz3, hc_tr htr3, hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hc_oL u3).2.1, hoLy3, hoLy2_u]
      simp only [List.length_cons, List.sum_cons]; omega
    · rw [(hc_oL u3).2.2, hoLz3, hoLz2_u]
      simp only [List.length_cons]; omega
    · rw [(hc_app u3).1, (hc_app u3).2.2, (hc_app (z3 u3)).2.2, hx3_z3]
    · rw [(hc_app u3).1]; exact fun h => hx3_ne (e.injective h)
    · rw [(hc_app u3).1, (hc_app (x3 u3)).1, hx3_xx]
    · intro v hv
      obtain ⟨w, rfl⟩ := e.surjective v
      exact (hc_sc u3 w).2.1.mpr (hy3_all w ((hc_sc u3 w).2.2.mp hv))

private def r31p_tail_len (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  match L with
  | [] => 2
  | [(c0, _, _)] => c0
  | (c0, _, _) :: rest => c0 + r31p_tail_len rest - 2

private def r31p_tail_z_ms (L : List (ℕ × ℕ × ℕ)) : Multiset ℕ :=
  match L with
  | [] => 0
  | [(c0, w_in, u_cnt)] => {c0 + w_in + 2 * u_cnt}
  | (c0, w_in, u_cnt) :: (c0', w_next, u') :: rest =>
      (c0 + w_in + w_next + 2 * u_cnt) ::ₘ r31p_tail_z_ms ((c0', w_next, u') :: rest)

private def r31p_tail_Wsum (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  (L.map (fun t => t.2.1)).sum

private def r31p_tail_Usum (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  (L.map (fun t => t.2.2)).sum

private def r31p_tail_head_w (L : List (ℕ × ℕ × ℕ)) : ℕ :=
  match L with
  | [] => 0
  | (_, w_in, _) :: _ => w_in

private lemma r31p_tail_len_ge2 (L : List (ℕ × ℕ × ℕ)) (h : ∀ t ∈ L, 2 ≤ t.1) :
    2 ≤ r31p_tail_len L := by
  induction L with
  | nil => simp [r31p_tail_len]
  | cons hd rest ih =>
    rcases hd with ⟨c0, w_in, u_cnt⟩
    have hc0 : 2 ≤ c0 := h (c0, w_in, u_cnt) (by simp)
    cases rest with
    | nil => simpa [r31p_tail_len] using hc0
    | cons hd2 rest2 =>
      have hrest : 2 ≤ r31p_tail_len (hd2 :: rest2) := ih (fun t ht => h t (by simp [ht]))
      dsimp only [r31p_tail_len]
      omega

private lemma r31p_build_H1_path {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (tip : Fin d)
    (tail : List (ℕ × ℕ × ℕ)) (hne : tail ≠ []) (hc0 : ∀ t ∈ tail, 2 ≤ t.1)
    (hxtip : x tip ≠ tip) (hzdiff : ¬ z.SameCycle tip (x tip))
    (hoLtip : oL z tip = r31p_tail_len tail)
    (hy_all : ∀ v : Fin d, z.SameCycle tip v → y.SameCycle tip v) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * ((tail.length - 1) + r31p_tail_Wsum tail + r31p_tail_Usum tail))))
      (ι : Fin d ↪ Fin (d + 2 * ((tail.length - 1) + r31p_tail_Wsum tail + r31p_tail_Usum tail))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x +
        Multiset.replicate ((tail.length - 1) + r31p_tail_Wsum tail + r31p_tail_Usum tail) 2 ∧
      fullCycleType y' + {oL y tip} =
        fullCycleType y + {oL y tip + 2 * (tail.length - 1) + r31p_tail_Usum tail} +
        Multiset.replicate (r31p_tail_Wsum tail) 2 + Multiset.replicate (r31p_tail_Usum tail) 1 ∧
      fullCycleType z' + {r31p_tail_len tail, oL z (x tip)} =
        fullCycleType z + r31p_tail_z_ms tail + {oL z (x tip) + r31p_tail_head_w tail} ∧
      oL y' (ι tip) = oL y tip + 2 * (tail.length - 1) + r31p_tail_Usum tail ∧
      oL z' (ι (x tip)) = oL z (x tip) + r31p_tail_head_w tail ∧
      (∀ v : Fin d, y.SameCycle tip v → y'.SameCycle (ι tip) (ι v) ∧
        oL y' (ι v) = oL y tip + 2 * (tail.length - 1) + r31p_tail_Usum tail) ∧
      (∀ v : Fin d, ¬ x.SameCycle tip v → x' (ι v) = ι (x v) ∧ oL x' (ι v) = oL x v ∧
        (∀ w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w)) ∧
      (∀ v : Fin d, z.SameCycle (x tip) v → z'.SameCycle (ι (x tip)) (ι v) ∧
        oL z' (ι v) = oL z (x tip) + r31p_tail_head_w tail) ∧
      (∀ v : Fin d, ¬ z.SameCycle tip v → ¬ z.SameCycle (x tip) v →
        ¬ z'.SameCycle (ι (x tip)) (ι v) ∧ oL z' (ι v) = oL z v ∧
        (∀ w : Fin d, z'.SameCycle (ι v) (ι w) ↔ z.SameCycle v w)) := by
  induction tail generalizing d x y z tip with
  | nil => exact absurd rfl hne
  | cons hd rest ih =>
    rcases hd with ⟨c0, w_in, u_cnt⟩
    have hc0_ge : 2 ≤ c0 := hc0 (c0, w_in, u_cnt) (by simp)
    cases rest with
    | nil =>
      -- Base case: single node [(c0, w_in, u_cnt)]
      dsimp only [r31p_tail_len] at hoLtip
      rcases r31p_subdiv_x_any_y2_diff_iter hxyz htr tip hxtip hzdiff w_in with
        ⟨x1, y1, z1, ι1, _, hxyz1, htr1, hfx1, hfy1, hfz1, hns1, hoLz1_tip, hoLz1_par,
          hy1_p, _, hx1_n, hz1_stip, hz1_spar, hz1_n⟩
      rcases r31p_glue_E1_iter hxyz1 htr1 (ι1 tip) u_cnt with
        ⟨x2, y2, z2, ι2, hxyz2, htr2, hfx2, hfy2, hfz2, hoLy2_tip, _, hx2_p, hy2_s, _, _, hz2_n⟩
      have hdim : (d + 2 * w_in) + 2 * u_cnt =
          d + 2 * (([(c0, w_in, u_cnt)].length - 1) + r31p_tail_Wsum [(c0, w_in, u_cnt)] +
            r31p_tail_Usum [(c0, w_in, u_cnt)]) := by
        simp [r31p_tail_Wsum, r31p_tail_Usum]; omega
      let e := finCongr hdim
      rcases r31p_finCongr_props hdim x2 y2 z2 with
        ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
      let x' := e.permCongr x2
      let y' := e.permCongr y2
      let z' := e.permCongr z2
      let ι := (ι1.trans ι2).trans e.toEmbedding
      have hfx' : fullCycleType x' = fullCycleType x +
          Multiset.replicate (([(c0, w_in, u_cnt)].length - 1) +
            r31p_tail_Wsum [(c0, w_in, u_cnt)] + r31p_tail_Usum [(c0, w_in, u_cnt)]) 2 := by
        rw [hc_fx, hfx2, hfx1, add_assoc, ← Multiset.replicate_add]
        congr 2; simp [r31p_tail_Wsum, r31p_tail_Usum]
      have hfy' : fullCycleType y' + {oL y tip} =
          fullCycleType y + {oL y tip + 2 * ([(c0, w_in, u_cnt)].length - 1) +
            r31p_tail_Usum [(c0, w_in, u_cnt)]} +
          Multiset.replicate (r31p_tail_Wsum [(c0, w_in, u_cnt)]) 2 +
          Multiset.replicate (r31p_tail_Usum [(c0, w_in, u_cnt)]) 1 := by
        rw [hc_fy]
        rw [(hy1_p tip).1] at hfy2
        rw [hfy2, hfy1]
        simp only [List.length_singleton, Nat.sub_self, mul_zero, add_zero,
          r31p_tail_Wsum, r31p_tail_Usum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ac_rfl
      have hfz' : fullCycleType z' + {r31p_tail_len [(c0, w_in, u_cnt)], oL z (x tip)} =
          fullCycleType z + r31p_tail_z_ms [(c0, w_in, u_cnt)] +
            {oL z (x tip) + r31p_tail_head_w [(c0, w_in, u_cnt)]} := by
        rw [hc_fz]
        rw [hoLtip] at hfz1 hoLz1_tip
        rw [hoLz1_tip] at hfz2
        dsimp only [r31p_tail_len, r31p_tail_z_ms, r31p_tail_head_w]
        have hp1 : ({c0, oL z (x tip)} : Multiset ℕ) = {c0} + {oL z (x tip)} := rfl
        have hp2 : ({c0 + w_in, oL z (x tip) + w_in} : Multiset ℕ) =
            {c0 + w_in} + {oL z (x tip) + w_in} := rfl
        rw [hp1, hp2] at hfz1
        rw [hp1]
        have hsum : (fullCycleType z2 + ({c0} + {oL z (x tip)})) + {c0 + w_in} =
            (fullCycleType z + {c0 + w_in + 2 * u_cnt} + {oL z (x tip) + w_in}) + {c0 + w_in} := by
          calc (fullCycleType z2 + ({c0} + {oL z (x tip)})) + {c0 + w_in}
              = (fullCycleType z2 + {c0 + w_in}) + ({c0} + {oL z (x tip)}) := by ac_rfl
            _ = (fullCycleType z1 + {c0 + w_in + 2 * u_cnt}) + ({c0} + {oL z (x tip)}) := by rw [hfz2]
            _ = (fullCycleType z1 + ({c0} + {oL z (x tip)})) + {c0 + w_in + 2 * u_cnt} := by ac_rfl
            _ = (fullCycleType z + ({c0 + w_in} + {oL z (x tip) + w_in})) + {c0 + w_in + 2 * u_cnt} := by
                  rw [hfz1]
            _ = (fullCycleType z + {c0 + w_in + 2 * u_cnt} + {oL z (x tip) + w_in}) + {c0 + w_in} := by ac_rfl
        exact add_right_cancel hsum
      refine ⟨x', y', z', ι, hc_xyz hxyz2, hc_tr htr2, hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change oL y' (e (ι2 (ι1 tip))) = _
        rw [(hc_oL _).2.1, hoLy2_tip, (hy1_p tip).1]
        simp [r31p_tail_Usum]
      · change oL z' (e (ι2 (ι1 (x tip)))) = _
        rw [(hc_oL _).2.2, (hz2_n (ι1 (x tip)) hns1).2.1, hoLz1_par]
        rfl
      · intro v hv
        have hv1 : y1.SameCycle (ι1 tip) (ι1 v) := ((hy1_p tip).2 v).mpr hv
        have hv2 := hy2_s (ι1 v) hv1
        refine ⟨?_, ?_⟩
        · change y'.SameCycle (e (ι2 (ι1 tip))) (e (ι2 (ι1 v)))
          exact (hc_sc _ _).2.1.mpr hv2.1
        · change oL y' (e (ι2 (ι1 v))) = _
          rw [(hc_oL _).2.1, hv2.2, (hy1_p tip).1]
          simp [r31p_tail_Usum]
      · intro v hv
        have h1 := hx1_n v hv
        have h2 := hx2_p (ι1 v)
        refine ⟨?_, ?_, fun w => ?_⟩
        · change x' (e (ι2 (ι1 v))) = e (ι2 (ι1 (x v)))
          rw [(hc_app _).1, h2.1, h1.1]
        · change oL x' (e (ι2 (ι1 v))) = _
          rw [(hc_oL _).1, h2.2.1, h1.2.1]
        · change x'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
          rw [(hc_sc _ _).1, h2.2.2 (ι1 w), h1.2.2 w]
      · intro v hv
        have hv1 := hz1_spar v hv
        have hns1_v : ¬ z1.SameCycle (ι1 tip) (ι1 v) := fun h => hns1 (h.trans hv1.1.symm)
        have hv2 := hz2_n (ι1 v) hns1_v
        refine ⟨?_, ?_⟩
        · change z'.SameCycle (e (ι2 (ι1 (x tip)))) (e (ι2 (ι1 v)))
          rw [(hc_sc _ _).2.2, (hz2_n (ι1 (x tip)) hns1).2.2 (ι1 v)]
          exact hv1.1
        · change oL z' (e (ι2 (ι1 v))) = _
          rw [(hc_oL _).2.2, hv2.2.1, hv1.2]
          rfl
      · intro v hntip hnpar
        have h1 := hz1_n v hntip hnpar
        have h2 := hz2_n (ι1 v) h1.1
        refine ⟨?_, ?_, fun w => ?_⟩
        · change ¬ z'.SameCycle (e (ι2 (ι1 (x tip)))) (e (ι2 (ι1 v)))
          rw [(hc_sc _ _).2.2, (hz2_n (ι1 (x tip)) hns1).2.2 (ι1 v)]
          exact h1.2.1
        · change oL z' (e (ι2 (ι1 v))) = _
          rw [(hc_oL _).2.2, h2.2.1, h1.2.2.1]
        · change z'.SameCycle (e (ι2 (ι1 v))) (e (ι2 (ι1 w))) ↔ _
          rw [(hc_sc _ _).2.2, h2.2.2 (ι1 w), h1.2.2.2 w]
    | cons hd2 rest2 =>
      -- Inductive case: tail = (c0, w_in, u_cnt) :: rest where rest = hd2 :: rest2
      let rest := hd2 :: rest2
      rcases hd2 with ⟨c0', w_next, u'⟩
      have hrest_ne : rest ≠ [] := List.cons_ne_nil _ _
      have hrest_c0 : ∀ t ∈ rest, 2 ≤ t.1 := fun t ht => hc0 t (by simp [rest, ht])
      have hLrest_ge : 2 ≤ r31p_tail_len rest := r31p_tail_len_ge2 rest hrest_c0
      let L_rest := r31p_tail_len rest
      let L_cur := r31p_tail_len ((c0, w_in, u_cnt) :: rest)
      have hLcur_eq : L_cur = c0 + L_rest - 2 := rfl
      -- Step 1: split rest off tip's z-cycle at p = z tip with c_new = L_rest
      have hsc_tz : z.SameCycle tip (z tip) := ⟨1, by simp⟩
      have hoLz_ztip : oL z (z tip) = L_cur := by
        rw [← oL_of_sameCycle hsc_tz, hoLtip]
      have hy_same_split : y.SameCycle (z tip) ((z ^ (L_rest - 1)) (z tip)) := by
        have h1 : y.SameCycle tip (z tip) := hy_all (z tip) hsc_tz
        have h2 : y.SameCycle tip ((z ^ (L_rest - 1)) (z tip)) :=
          hy_all _ (hsc_tz.trans (sameCycle_of_nat_pow rfl))
        exact h1.symm.trans h2
      rcases r31p_insert_x2_split_z_aux hxyz htr (z tip) L_rest (by omega)
        (by rw [hoLz_ztip]; omega) hy_same_split with
        ⟨x1, y1, z1, ι1, a1, b1, hxyz1, htr1, hab1, hxa1, hxb1, hfx1, hfy1, hfz1, hns1_ab,
          hoLz1_a, hoLz1_b, hypa1, hypb1, hoya1, _, _, hzb1_arc, hx1_p, hy1_s, _, hz1_n,
          hcover1, hne1_ab, _⟩
      rw [hoLz_ztip] at hfz1 hoLz1_b hzb1_arc
      have hoLz1_b_eq : oL z1 b1 = c0 := by rw [hoLz1_b]; omega
      have hztip_back : (z ^ (L_cur - 1)) (z tip) = tip := by
        have hper := (r31p_pow_inj_and_period z tip).1
        have hLcur_ge2 : 2 ≤ L_cur := by omega
        have hexp : L_cur - 1 + 1 = oL z tip := by
          rw [hoLtip]
          exact Nat.sub_add_cancel (by omega)
        rw [← Perm.mul_apply, ← pow_succ, hexp]
        exact hper
      have hz1_btip : z1.SameCycle b1 (ι1 tip) := by
        have h := hzb1_arc (L_cur - 1) (by omega) (by omega)
        rwa [hztip_back] at h
      have hoLy_ztip : oL y (z tip) = oL y tip := (oL_of_sameCycle (hy_all (z tip) hsc_tz)).symm
      rw [hoLy_ztip] at hfy1 hoya1
      have hy1_atip : y1.SameCycle a1 (ι1 tip) :=
        hypa1.symm.trans (hy1_s tip (hy_all (z tip) hsc_tz).symm).1
      have hy1_all_a : ∀ w : Fin (d + 2), z1.SameCycle a1 w → y1.SameCycle a1 w := by
        intro w hw
        rcases hcover1 w with rfl | rfl | ⟨v, rfl⟩
        · exact SameCycle.refl _ _
        · exact absurd hw hns1_ab
        · have hzv : z.SameCycle (z tip) v := by
            by_contra hnv
            exact (hz1_n v hnv).1 hw
          have hyv : y.SameCycle (z tip) v :=
            (hy_all (z tip) hsc_tz).symm.trans (hy_all v (hsc_tz.trans hzv))
          exact hypa1.symm.trans (hy1_s v hyv).1
      have hnx1_a : ∀ v : Fin d, ¬ x1.SameCycle a1 (ι1 v) := by
        intro v hsc
        rcases (r31p_sameCycle_of_two_cycle hab1 hxa1 hxb1 (ι1 v)).mp hsc with h1 | h2
        · exact (hne1_ab v).1 h1
        · exact (hne1_ab v).2 h2
      -- Step 2: recurse on rest at a1 (with x1 a1 = b1)
      have hx1_a_ne : x1 a1 ≠ a1 := by rw [hxa1]; exact hab1.symm
      have hz1_diff_a : ¬ z1.SameCycle a1 (x1 a1) := by rw [hxa1]; exact hns1_ab
      rcases ih hxyz1 htr1 a1 hrest_ne hrest_c0 hx1_a_ne hz1_diff_a hoLz1_a hy1_all_a with
        ⟨x2, y2, z2, ι2, hxyz2, htr2, hfx2, hfy2, hfz2, hoLy2_a, hoLz2_b, hy2_s, hx2_n,
          hz2_sb, hz2_n⟩
      rw [hxa1] at hfz2 hoLz2_b hz2_sb hz2_n
      have hw_next_eq : r31p_tail_head_w rest = w_next := rfl
      rw [hw_next_eq] at hfz2 hoLz2_b hz2_sb
      have hns_zpar : ¬ z.SameCycle (z tip) (x tip) := fun h => hzdiff (hsc_tz.trans h)
      have hz1_npar := hz1_n (x tip) hns_zpar
      have hz2_btip := hz2_sb (ι1 tip) hz1_btip
      have hz2_npar := hz2_n (ι1 (x tip)) hz1_npar.1 hz1_npar.2.1
      have hx2_tip : x2 (ι2 (ι1 tip)) = ι2 (ι1 (x tip)) := by
        rw [(hx2_n (ι1 tip) (hnx1_a tip)).1, (hx1_p tip).1]
      have hx2_tip_ne : x2 (ι2 (ι1 tip)) ≠ ι2 (ι1 tip) := by
        rw [hx2_tip]; exact fun h => hxtip (ι1.injective (ι2.injective h))
      have hz2_diff_tip : ¬ z2.SameCycle (ι2 (ι1 tip)) (x2 (ι2 (ι1 tip))) := by
        rw [hx2_tip]
        exact fun h => hz2_npar.1 (hz2_btip.1.trans h)
      have hoLz2_tip : oL z2 (ι2 (ι1 tip)) = c0 + w_next := by
        rw [hz2_btip.2, hoLz1_b_eq]
      have hoLz2_par : oL z2 (x2 (ι2 (ι1 tip))) = oL z (x tip) := by
        rw [hx2_tip, hz2_npar.2.1, hz1_npar.2.2.1]
      -- Step 3: subdiv w_in times on (ι2 (ι1 tip), x2 (ι2 (ι1 tip)))
      rcases r31p_subdiv_x_any_y2_diff_iter hxyz2 htr2 (ι2 (ι1 tip)) hx2_tip_ne hz2_diff_tip w_in with
        ⟨x3, y3, z3, ι3, _, hxyz3, htr3, hfx3, hfy3, hfz3, hns3_tp, hoLz3_tip, hoLz3_par,
          hy3_p, _, hx3_n, _, hz3_spar, hz3_n⟩
      rw [hx2_tip] at hns3_tp hoLz3_par hz3_spar hz3_n
      rw [hoLz2_tip, hoLz2_par] at hfz3
      rw [hoLz2_tip] at hoLz3_tip
      have hoLz2_par' : oL z2 (ι2 (ι1 (x tip))) = oL z (x tip) := by rwa [hx2_tip] at hoLz2_par
      rw [hoLz2_par'] at hoLz3_par
      -- Step 4: glue E1 u_cnt times at ι3 (ι2 (ι1 tip))
      rcases r31p_glue_E1_iter hxyz3 htr3 (ι3 (ι2 (ι1 tip))) u_cnt with
        ⟨x4, y4, z4, ι4, hxyz4, htr4, hfx4, hfy4, hfz4, hoLy4_tip, _, hx4_p, hy4_s, _, _, hz4_n⟩
      -- Cast to target dimension
      have hdim : (((d + 2) + 2 * ((rest.length - 1) + r31p_tail_Wsum rest + r31p_tail_Usum rest)) +
          2 * w_in) + 2 * u_cnt =
          d + 2 * ((((c0, w_in, u_cnt) :: rest).length - 1) +
            r31p_tail_Wsum ((c0, w_in, u_cnt) :: rest) +
            r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)) := by
        simp only [List.length_cons, r31p_tail_Wsum, r31p_tail_Usum, List.map_cons, List.sum_cons,
          rest]
        omega
      let e := finCongr hdim
      rcases r31p_finCongr_props hdim x4 y4 z4 with
        ⟨hc_xyz, hc_tr, hc_fx, hc_fy, hc_fz, hc_app, hc_oL, hc_sc⟩
      let x' := e.permCongr x4
      let y' := e.permCongr y4
      let z' := e.permCongr z4
      let ι := (((ι1.trans ι2).trans ι3).trans ι4).trans e.toEmbedding
      have hfx' : fullCycleType x' = fullCycleType x +
          Multiset.replicate ((((c0, w_in, u_cnt) :: rest).length - 1) +
            r31p_tail_Wsum ((c0, w_in, u_cnt) :: rest) +
            r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)) 2 := by
        rw [hc_fx, hfx4, hfx3, hfx2, hfx1]
        have hstep : fullCycleType x + {2} +
            Multiset.replicate ((rest.length - 1) + r31p_tail_Wsum rest + r31p_tail_Usum rest) 2 +
            Multiset.replicate w_in 2 + Multiset.replicate u_cnt 2 =
            fullCycleType x +
              Multiset.replicate (1 + ((rest.length - 1) + r31p_tail_Wsum rest +
                r31p_tail_Usum rest) + w_in + u_cnt) 2 := by
          conv_rhs =>
            rw [Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_add,
              Multiset.replicate_one]
          ac_rfl
        rw [hstep]
        congr 2
        simp only [List.length_cons, r31p_tail_Wsum, r31p_tail_Usum, List.map_cons, List.sum_cons,
          rest]
        omega
      have hoLy2_tip : oL y2 (ι2 (ι1 tip)) =
          oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest := by
        rw [(hy2_s (ι1 tip) hy1_atip).2, hoya1]
      have hoLy3_tip : oL y3 (ι3 (ι2 (ι1 tip))) =
          oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest := by
        rw [(hy3_p (ι2 (ι1 tip))).1, hoLy2_tip]
      have hW_eq : oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest + u_cnt =
          oL y tip + 2 * (((c0, w_in, u_cnt) :: rest).length - 1) +
            r31p_tail_Usum ((c0, w_in, u_cnt) :: rest) := by
        simp only [List.length_cons, r31p_tail_Usum, List.map_cons, List.sum_cons, rest]; omega
      have hfy' : fullCycleType y' + {oL y tip} =
          fullCycleType y + {oL y tip + 2 * (((c0, w_in, u_cnt) :: rest).length - 1) +
            r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)} +
          Multiset.replicate (r31p_tail_Wsum ((c0, w_in, u_cnt) :: rest)) 2 +
          Multiset.replicate (r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)) 1 := by
        rw [hc_fy]
        rw [hoya1] at hfy2
        rw [hoLy3_tip] at hfy4
        have hfy2' : fullCycleType y2 + {oL y tip} =
            fullCycleType y + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
            Multiset.replicate (r31p_tail_Wsum rest) 2 + Multiset.replicate (r31p_tail_Usum rest) 1 := by
          have hsum : (fullCycleType y2 + {oL y tip}) + {oL y tip + 2} =
              (fullCycleType y + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
                Multiset.replicate (r31p_tail_Wsum rest) 2 +
                Multiset.replicate (r31p_tail_Usum rest) 1) + {oL y tip + 2} := by
            calc (fullCycleType y2 + {oL y tip}) + {oL y tip + 2}
                = (fullCycleType y2 + {oL y tip + 2}) + {oL y tip} := by ac_rfl
              _ = (fullCycleType y1 + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
                    Multiset.replicate (r31p_tail_Wsum rest) 2 +
                    Multiset.replicate (r31p_tail_Usum rest) 1) + {oL y tip} := by rw [hfy2]
              _ = (fullCycleType y1 + {oL y tip}) +
                    {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
                    Multiset.replicate (r31p_tail_Wsum rest) 2 +
                    Multiset.replicate (r31p_tail_Usum rest) 1 := by ac_rfl
              _ = (fullCycleType y + {oL y tip + 2}) +
                    {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
                    Multiset.replicate (r31p_tail_Wsum rest) 2 +
                    Multiset.replicate (r31p_tail_Usum rest) 1 := by rw [hfy1]
              _ = _ := by ac_rfl
          exact add_right_cancel hsum
        have hsum : (fullCycleType y4 + {oL y tip}) +
              {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} =
            (fullCycleType y + {oL y tip + 2 * (((c0, w_in, u_cnt) :: rest).length - 1) +
                r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)} +
              Multiset.replicate (r31p_tail_Wsum ((c0, w_in, u_cnt) :: rest)) 2 +
              Multiset.replicate (r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)) 1) +
              {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} := by
          calc (fullCycleType y4 + {oL y tip}) +
                {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest}
              = (fullCycleType y4 + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest}) +
                  {oL y tip} := by ac_rfl
            _ = (fullCycleType y3 + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest + u_cnt} +
                  Multiset.replicate u_cnt 1) + {oL y tip} := by rw [hfy4]
            _ = (fullCycleType y2 + {oL y tip}) +
                  {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest + u_cnt} +
                  Multiset.replicate w_in 2 + Multiset.replicate u_cnt 1 := by rw [hfy3]; ac_rfl
            _ = (fullCycleType y + {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest} +
                  Multiset.replicate (r31p_tail_Wsum rest) 2 +
                  Multiset.replicate (r31p_tail_Usum rest) 1) +
                  {oL y tip + 2 + 2 * (rest.length - 1) + r31p_tail_Usum rest + u_cnt} +
                  Multiset.replicate w_in 2 + Multiset.replicate u_cnt 1 := by rw [hfy2']
            _ = _ := by
                  have hW_rep : Multiset.replicate (r31p_tail_Wsum ((c0, w_in, u_cnt) :: rest)) 2 =
                      Multiset.replicate w_in 2 + Multiset.replicate (r31p_tail_Wsum rest) 2 := by
                    simp only [r31p_tail_Wsum, List.map_cons, List.sum_cons, Multiset.replicate_add]
                  have hU_rep : Multiset.replicate (r31p_tail_Usum ((c0, w_in, u_cnt) :: rest)) 1 =
                      Multiset.replicate u_cnt 1 + Multiset.replicate (r31p_tail_Usum rest) 1 := by
                    simp only [r31p_tail_Usum, List.map_cons, List.sum_cons, Multiset.replicate_add]
                  rw [hW_eq, hW_rep, hU_rep]; ac_rfl
        exact add_right_cancel hsum
      have hfz' : fullCycleType z' + {L_cur, oL z (x tip)} =
          fullCycleType z + r31p_tail_z_ms ((c0, w_in, u_cnt) :: rest) +
            {oL z (x tip) + w_in} := by
        rw [hc_fz]
        rw [show L_cur + 2 - L_rest = c0 by omega] at hfz1
        rw [hoLz1_b_eq] at hfz2
        rw [hoLz3_tip] at hfz4
        have hfz2' : fullCycleType z2 + {L_cur} =
            fullCycleType z + r31p_tail_z_ms rest + {c0 + w_next} := by
          have hsum : (fullCycleType z2 + {L_cur}) + {L_rest, c0} =
              (fullCycleType z + r31p_tail_z_ms rest + {c0 + w_next}) + {L_rest, c0} := by
            calc (fullCycleType z2 + {L_cur}) + {L_rest, c0}
                = (fullCycleType z2 + {L_rest, c0}) + {L_cur} := by ac_rfl
              _ = (fullCycleType z1 + r31p_tail_z_ms rest + {c0 + w_next}) + {L_cur} := by rw [hfz2]
              _ = (fullCycleType z1 + {L_cur}) + r31p_tail_z_ms rest + {c0 + w_next} := by ac_rfl
              _ = (fullCycleType z + {L_rest, c0}) + r31p_tail_z_ms rest + {c0 + w_next} := by rw [hfz1]
              _ = _ := by ac_rfl
          exact add_right_cancel hsum
        have hp_lc : ({L_cur, oL z (x tip)} : Multiset ℕ) = {L_cur} + {oL z (x tip)} := rfl
        have hp_3l : ({c0 + w_next, oL z (x tip)} : Multiset ℕ) = {c0 + w_next} + {oL z (x tip)} := rfl
        have hp_3r : ({c0 + w_next + w_in, oL z (x tip) + w_in} : Multiset ℕ) =
            {c0 + w_next + w_in} + {oL z (x tip) + w_in} := rfl
        rw [hp_3l, hp_3r] at hfz3
        have hfz3' : fullCycleType z3 + ({L_cur} + {oL z (x tip)}) =
            fullCycleType z + r31p_tail_z_ms rest + ({c0 + w_next + w_in} + {oL z (x tip) + w_in}) := by
          have hsum : (fullCycleType z3 + ({L_cur} + {oL z (x tip)})) + {c0 + w_next} =
              (fullCycleType z + r31p_tail_z_ms rest +
                ({c0 + w_next + w_in} + {oL z (x tip) + w_in})) + {c0 + w_next} := by
            calc (fullCycleType z3 + ({L_cur} + {oL z (x tip)})) + {c0 + w_next}
                = (fullCycleType z3 + ({c0 + w_next} + {oL z (x tip)})) + {L_cur} := by ac_rfl
              _ = (fullCycleType z2 + ({c0 + w_next + w_in} + {oL z (x tip) + w_in})) + {L_cur} := by
                    rw [hfz3]
              _ = (fullCycleType z2 + {L_cur}) + ({c0 + w_next + w_in} + {oL z (x tip) + w_in}) := by
                    ac_rfl
              _ = (fullCycleType z + r31p_tail_z_ms rest + {c0 + w_next}) +
                    ({c0 + w_next + w_in} + {oL z (x tip) + w_in}) := by rw [hfz2']
              _ = _ := by ac_rfl
          exact add_right_cancel hsum
        rw [hp_lc]
        have hms : r31p_tail_z_ms ((c0, w_in, u_cnt) :: rest) =
            r31p_tail_z_ms rest + {c0 + w_next + w_in + 2 * u_cnt} := by
          change (c0 + w_in + w_next + 2 * u_cnt) ::ₘ r31p_tail_z_ms rest = _
          rw [← multiset_add_singleton, show c0 + w_in + w_next + 2 * u_cnt =
            c0 + w_next + w_in + 2 * u_cnt by omega]
        rw [hms]
        have hsum : (fullCycleType z4 + ({L_cur} + {oL z (x tip)})) + {c0 + w_next + w_in} =
            (fullCycleType z + (r31p_tail_z_ms rest + {c0 + w_next + w_in + 2 * u_cnt}) +
              {oL z (x tip) + w_in}) + {c0 + w_next + w_in} := by
          calc (fullCycleType z4 + ({L_cur} + {oL z (x tip)})) + {c0 + w_next + w_in}
              = (fullCycleType z4 + {c0 + w_next + w_in}) + ({L_cur} + {oL z (x tip)}) := by ac_rfl
            _ = (fullCycleType z3 + {c0 + w_next + w_in + 2 * u_cnt}) +
                  ({L_cur} + {oL z (x tip)}) := by rw [hfz4]
            _ = (fullCycleType z3 + ({L_cur} + {oL z (x tip)})) +
                  {c0 + w_next + w_in + 2 * u_cnt} := by ac_rfl
            _ = (fullCycleType z + r31p_tail_z_ms rest +
                  ({c0 + w_next + w_in} + {oL z (x tip) + w_in})) +
                  {c0 + w_next + w_in + 2 * u_cnt} := by rw [hfz3']
            _ = _ := by ac_rfl
        exact add_right_cancel hsum
      refine ⟨x', y', z', ι, hc_xyz hxyz4, hc_tr htr4, hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change oL y' (e (ι4 (ι3 (ι2 (ι1 tip))))) = _
        rw [(hc_oL _).2.1, hoLy4_tip, hoLy3_tip, hW_eq]
      · change oL z' (e (ι4 (ι3 (ι2 (ι1 (x tip)))))) = _
        rw [(hc_oL _).2.2, (hz4_n _ hns3_tp).2.1, hoLz3_par]
        rfl
      · intro v hv
        have hv1 : y1.SameCycle a1 (ι1 v) :=
          hypa1.symm.trans (hy1_s v ((hy_all (z tip) hsc_tz).symm.trans hv)).1
        have hv2 : y2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)) :=
          (hy2_s (ι1 tip) hy1_atip).1.symm.trans (hy2_s (ι1 v) hv1).1
        have hv3 : y3.SameCycle (ι3 (ι2 (ι1 tip))) (ι3 (ι2 (ι1 v))) :=
          ((hy3_p (ι2 (ι1 tip))).2 (ι2 (ι1 v))).mpr hv2
        have hv4 := hy4_s (ι3 (ι2 (ι1 v))) hv3
        refine ⟨?_, ?_⟩
        · change y'.SameCycle (e (ι4 (ι3 (ι2 (ι1 tip))))) (e (ι4 (ι3 (ι2 (ι1 v)))))
          exact (hc_sc _ _).2.1.mpr hv4.1
        · change oL y' (e (ι4 (ι3 (ι2 (ι1 v))))) = _
          rw [(hc_oL _).2.1, hv4.2, hoLy3_tip, hW_eq]
      · intro v hv
        have h2 := hx2_n (ι1 v) (hnx1_a v)
        have hnx2 : ¬ x2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)) := by
          rw [(hx2_n (ι1 tip) (hnx1_a tip)).2.2 (ι1 v), (hx1_p tip).2.2 v]
          exact hv
        have h3 := hx3_n (ι2 (ι1 v)) hnx2
        have h4 := hx4_p (ι3 (ι2 (ι1 v)))
        refine ⟨?_, ?_, fun w => ?_⟩
        · change x' (e (ι4 (ι3 (ι2 (ι1 v))))) = e (ι4 (ι3 (ι2 (ι1 (x v)))))
          rw [(hc_app _).1, h4.1, h3.1, h2.1, (hx1_p v).1]
        · change oL x' (e (ι4 (ι3 (ι2 (ι1 v))))) = oL x v
          rw [(hc_oL _).1, h4.2.1, h3.2.1, h2.2.1, (hx1_p v).2.1]
        · change x'.SameCycle (e (ι4 (ι3 (ι2 (ι1 v))))) (e (ι4 (ι3 (ι2 (ι1 w))))) ↔ x.SameCycle v w
          rw [(hc_sc _ _).1, h4.2.2 _, h3.2.2 _, h2.2.2 _, (hx1_p v).2.2 w]
      · intro v hv
        have hnzv : ¬ z.SameCycle (z tip) v := fun h => hzdiff ((hsc_tz.trans h).trans hv.symm)
        have h1v := hz1_n v hnzv
        have h2v := hz2_n (ι1 v) h1v.1 h1v.2.1
        have hz2_pv : z2.SameCycle (ι2 (ι1 (x tip))) (ι2 (ι1 v)) := by
          rw [hz2_npar.2.2 (ι1 v), hz1_npar.2.2.2 v]
          exact hv
        have h3v := hz3_spar (ι2 (ι1 v)) hz2_pv
        have hns3_v : ¬ z3.SameCycle (ι3 (ι2 (ι1 tip))) (ι3 (ι2 (ι1 v))) :=
          fun h => hns3_tp (h.trans h3v.1.symm)
        have h4v := hz4_n (ι3 (ι2 (ι1 v))) hns3_v
        refine ⟨?_, ?_⟩
        · change z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 (x tip)))))) (e (ι4 (ι3 (ι2 (ι1 v)))))
          rw [(hc_sc _ _).2.2, (hz4_n _ hns3_tp).2.2 _]
          exact h3v.1
        · change oL z' (e (ι4 (ι3 (ι2 (ι1 v))))) = _
          rw [(hc_oL _).2.2, h4v.2.1, h3v.2, ← hx2_tip, hoLz2_par]
          rfl
      · intro v hntip hnpar
        have hnzv : ¬ z.SameCycle (z tip) v := fun h => hntip (hsc_tz.trans h)
        have h1v := hz1_n v hnzv
        have h2v := hz2_n (ι1 v) h1v.1 h1v.2.1
        have hns2_tv : ¬ z2.SameCycle (ι2 (ι1 tip)) (ι2 (ι1 v)) :=
          fun h => h2v.1 (hz2_btip.1.trans h)
        have hns2_pv : ¬ z2.SameCycle (ι2 (ι1 (x tip))) (ι2 (ι1 v)) := by
          rw [hz2_npar.2.2 (ι1 v), hz1_npar.2.2.2 v]
          exact hnpar
        have h3v := hz3_n (ι2 (ι1 v)) hns2_tv hns2_pv
        have h4v := hz4_n (ι3 (ι2 (ι1 v))) h3v.1
        refine ⟨?_, ?_, fun w => ?_⟩
        · change ¬ z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 (x tip)))))) (e (ι4 (ι3 (ι2 (ι1 v)))))
          rw [(hc_sc _ _).2.2, (hz4_n _ hns3_tp).2.2 _]
          exact h3v.2.1
        · change oL z' (e (ι4 (ι3 (ι2 (ι1 v))))) = oL z v
          rw [(hc_oL _).2.2, h4v.2.1, h3v.2.2.1, h2v.2.1, h1v.2.2.1]
        · change z'.SameCycle (e (ι4 (ι3 (ι2 (ι1 v))))) (e (ι4 (ι3 (ι2 (ι1 w))))) ↔ z.SameCycle v w
          rw [(hc_sc _ _).2.2, h4v.2.2 _, h3v.2.2.2 _, h2v.2.2 _, h1v.2.2.2 w]

private def r31p_mk_tail (rest_big : List (ℕ × ℕ)) (ws : List ℕ) : List (ℕ × ℕ × ℕ) :=
  match rest_big, ws with
  | [], _ => []
  | [(c', u_cnt)], w_in :: _ => [(c' - w_in, w_in, u_cnt)]
  | (c', u_cnt) :: b2 :: bs, w_in :: w_out :: wr =>
      (c' - w_in - w_out, w_in, u_cnt) :: r31p_mk_tail (b2 :: bs) (w_out :: wr)
  | _, _ => []

private lemma r31p_mk_tail_props (rest_big : List (ℕ × ℕ)) (ws : List ℕ)
    (hne : rest_big ≠ []) (hlen : ws.length = rest_big.length)
    (hcap : ∀ i (hi : i < rest_big.length), ws.getD i 0 + ws.getD (i + 1) 0 + 2 ≤ rest_big[i].1) :
    let tail := r31p_mk_tail rest_big ws
    tail.length = rest_big.length ∧
    (∀ t ∈ tail, 2 ≤ t.1) ∧
    r31p_tail_Wsum tail = ws.sum ∧
    r31p_tail_Usum tail = (rest_big.map Prod.snd).sum ∧
    r31p_tail_head_w tail = ws.getD 0 0 ∧
    r31p_tail_z_ms tail = (rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) ∧
    r31p_tail_len tail + 2 * (rest_big.length - 1) + 2 * ws.sum =
      (rest_big.map Prod.fst).sum + ws.getD 0 0 ∧
    ((∀ i (hi : i < rest_big.length), ws.getD i 0 + ws.getD (i + 1) 0 + 2 = rest_big[i].1) →
      r31p_tail_len tail = 2) := by
  induction rest_big generalizing ws with
  | nil => exact absurd rfl hne
  | cons b1 bs ih =>
    rcases b1 with ⟨c1, u1⟩
    cases ws with
    | nil => simp at hlen
    | cons w0 wr =>
      cases bs with
      | nil =>
        cases wr with
        | cons _ _ => simp at hlen
        | nil =>
          have h0 := hcap 0 (by simp)
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
            List.getElem_cons_zero] at h0
          dsimp only [r31p_mk_tail]
          refine ⟨rfl, fun t ht => by simp at ht; subst ht; omega,
            by simp [r31p_tail_Wsum], by simp [r31p_tail_Usum], rfl, ?_, ?_, ?_⟩
          · dsimp only [r31p_tail_z_ms]
            simp only [List.map_cons, List.map_nil, multiset_coe_cons_eq]
            congr 1; omega
          · simp only [r31p_tail_len, List.length_singleton, Nat.sub_self, mul_zero, add_zero,
              List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.getD_cons_zero]
            omega
          · intro heq
            have h0' := heq 0 (by simp)
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
              List.getElem_cons_zero] at h0'
            dsimp only [r31p_tail_len]; omega
      | cons b2 bs2 =>
        cases wr with
        | nil => simp at hlen
        | cons w1 wr2 =>
          have h0 := hcap 0 (by simp)
          simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
            List.getElem_cons_zero] at h0
          have hcap' : ∀ i (hi : i < (b2 :: bs2).length),
              (w1 :: wr2).getD i 0 + (w1 :: wr2).getD (i + 1) 0 + 2 ≤ (b2 :: bs2)[i].1 := by
            intro i hi
            have h := hcap (i + 1) (by simp at hi ⊢; omega)
            simpa [List.getD_cons_succ, List.getElem_cons_succ] using h
          have hrec := ih (w1 :: wr2) (List.cons_ne_nil _ _) (by simp at hlen ⊢; omega) hcap'
          dsimp only at hrec
          rcases hrec with ⟨hlen', hc0', hW', hU', hhw', hms', hsum', htight'⟩
          set rest_tail := r31p_mk_tail (b2 :: bs2) (w1 :: wr2)
          have hrt_ne : rest_tail ≠ [] := by
            intro he; rw [he] at hlen'; simp at hlen'
          have hrt_ge2 : 2 ≤ r31p_tail_len rest_tail := r31p_tail_len_ge2 rest_tail hc0'
          dsimp only [r31p_mk_tail]
          have hlen_tot : ((c1 - w0 - w1, w0, u1) :: rest_tail).length = (b2 :: bs2).length + 1 := by
            rw [List.length_cons, hlen']
          have htl_eq : r31p_tail_len ((c1 - w0 - w1, w0, u1) :: rest_tail) =
              (c1 - w0 - w1) + r31p_tail_len rest_tail - 2 := by
            cases hrt : rest_tail with
            | nil => exact absurd hrt hrt_ne
            | cons _ _ => rfl
          have hms_eq : r31p_tail_z_ms ((c1 - w0 - w1, w0, u1) :: rest_tail) =
              ((c1 - w0 - w1) + w0 + w1 + 2 * u1) ::ₘ r31p_tail_z_ms rest_tail := by
            cases hrt : rest_tail with
            | nil => exact absurd hrt hrt_ne
            | cons hd_rt tl_rt =>
              rcases hd_rt with ⟨a_rt, b_rt, c_rt⟩
              have hb_rt : b_rt = w1 := by
                have h1 := hhw'
                rw [hrt] at h1
                simpa [r31p_tail_head_w] using h1
              subst hb_rt
              rfl
          refine ⟨hlen_tot, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
          · intro t ht
            simp only [List.mem_cons] at ht
            rcases ht with rfl | ht
            · omega
            · exact hc0' t ht
          · rw [r31p_tail_Wsum, List.map_cons, List.sum_cons, ← r31p_tail_Wsum, hW', List.sum_cons]; rfl
          · rw [r31p_tail_Usum, List.map_cons, List.sum_cons, ← r31p_tail_Usum, hU']; rfl
          · rw [hms_eq, hms', List.map_cons, multiset_coe_cons_eq]
            rw [show c1 - w0 - w1 + w0 + w1 + 2 * u1 = c1 + 2 * u1 by omega]; rfl
          · rw [htl_eq]
            simp only [List.length_cons, List.sum_cons, List.map_cons, List.getD_cons_zero] at hsum' ⊢
            omega
          · intro heq
            have h0' := heq 0 (by simp)
            simp only [Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
              List.getElem_cons_zero] at h0'
            have heq' : ∀ i (hi : i < (b2 :: bs2).length),
                (w1 :: wr2).getD i 0 + (w1 :: wr2).getD (i + 1) 0 + 2 = (b2 :: bs2)[i].1 := by
              intro i hi
              have h := heq (i + 1) (by simp at hi ⊢; omega)
              simpa [List.getD_cons_succ, List.getElem_cons_succ] using h
            have h2 := htight' heq'
            rw [htl_eq, h2]; omega

private lemma r31p_subdiv_same_or_zero {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hxu : x u ≠ u) (t0 : ℕ) (hsame : t0 > 0 → z.SameCycle u (x u)) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * t0))) (u' : Fin (d + 2 * t0)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = fullCycleType x + Multiset.replicate t0 2 ∧
      fullCycleType y' = fullCycleType y + Multiset.replicate t0 2 ∧
      fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 2 * t0} ∧
      oL y' u' = oL y u ∧ oL z' u' = oL z u + 2 * t0 := by
  by_cases ht0 : t0 = 0
  · subst ht0
    exact ⟨x, y, z, u, hxyz, htr, by simp, by simp, by simp, rfl, by simp⟩
  · rcases r31p_subdiv_x_any_y2_same_iter hxyz htr u hxu (hsame (by omega)) t0 with
      ⟨x', y', z', ι, _, hxyz', htr', hfx', hfy', hfz', hoLz', hy_p, _, _, _, _⟩
    exact ⟨x', y', z', ι u, hxyz', htr', hfx', hfy', hfz', (hy_p u).1, hoLz'⟩

private lemma r31p_solve_H1_ge2 {d h k s W b2 u d0 : ℕ}
    {x0 y0 z0 : Perm (Fin d0)} (u0 : Fin d0)
    (hxyz0 : x0 * y0 * z0 = 1) (htr0 : Transitive x0 y0 z0)
    (c'0 u_0 : ℕ) (rest_big : List (ℕ × ℕ)) (ones : List (ℕ × ℕ))
    (hrest_ne : rest_big ≠ [])
    (hbig_ge2 : ∀ p ∈ (c'0, u_0) :: rest_big, 2 ≤ p.1)
    (hbig_sort : ((c'0, u_0) :: rest_big).Pairwise (fun p q => p.1 ≥ q.1))
    (hd0_eq : d0 = 4 * h + s + 2 * ones.length + 2 * (ones.map Prod.snd).sum)
    (hfx0 : fullCycleType x0 =
      Multiset.replicate (2 * h + ones.length + (ones.map Prod.snd).sum) 2 + Multiset.replicate s 1)
    (hfy0 : fullCycleType y0 =
      (4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum) ::ₘ
        Multiset.replicate (ones.map Prod.snd).sum 1)
    (hfz0 : fullCycleType z0 =
      (4 * h + s + ones.length) ::ₘ (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ))
    (hoLy0 : oL y0 u0 = 4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum)
    (hoLz0 : oL z0 u0 = 4 * h + s + ones.length)
    (hxz0 : x0 u0 = z0 (z0 u0)) (hne0 : x0 u0 ≠ u0)
    (hy_all0 : ∀ v : Fin d0, z0.SameCycle u0 v → y0.SameCycle u0 v)
    (hh : 1 ≤ h)
    (hk_eq : k + 1 = b2 + u + (1 + rest_big.length + ones.length) + 2 * h)
    (hW_eq : W + 2 = 2 * (1 + rest_big.length + ones.length) + u + s + 4 * h)
    (hd_eq : d + 2 = 2 * (1 + rest_big.length + ones.length) + 2 * b2 + 2 * u + s + 4 * h)
    (hsnd_eq : u_0 + (rest_big.map Prod.snd).sum + (ones.map Prod.snd).sum = u)
    (hfst_eq : c'0 + (rest_big.map Prod.fst).sum + ones.length + 2 * u = d) :
    ∃ x y z : Perm (Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = Multiset.replicate k 2 + Multiset.replicate s 1 ∧
      fullCycleType y = W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1) ∧
      fullCycleType z =
        (((c'0, u_0) :: rest_big).map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
        (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) := by
  have hrb_pos : 1 ≤ rest_big.length := Nat.pos_of_ne_zero (fun h0 => hrest_ne (List.eq_nil_of_length_eq_zero h0))
  set U_ones := (ones.map Prod.snd).sum
  set W0 := 4 * h + s + 2 * ones.length + U_ones
  set L0 := 4 * h + s + ones.length
  set caps := ((c'0, u_0) :: rest_big).map (fun p => p.1 - 2)
  have hcaps_sort : caps.Pairwise (· ≥ ·) :=
    hbig_sort.map (fun p => p.1 - 2) (fun _ _ hab => by omega)
  rcases r31p_exists_linear_path_weights caps hcaps_sort b2 with
    ⟨ws, t0, hws_len, hws_sum, hws_le, hws_tight⟩
  have hws_len' : ws.length = rest_big.length := by
    simp only [caps, List.length_map, List.length_cons, Nat.add_sub_cancel] at hws_len
    exact hws_len
  have hcap_rest : ∀ i (hi : i < rest_big.length),
      ws.getD i 0 + ws.getD (i + 1) 0 + 2 ≤ rest_big[i].1 := by
    intro i hi
    have h := hws_le (i + 1) (by simp only [caps, List.length_map, List.length_cons]; omega)
    have hge : 2 ≤ rest_big[i].1 := hbig_ge2 rest_big[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
    simp only [Nat.zero_lt_succ, dif_pos, Nat.add_sub_cancel, caps, List.getElem_map,
      List.getElem_cons_succ] at h
    omega
  have hw0_le : ws.getD 0 0 + 2 ≤ c'0 := by
    have h := hws_le 0 (by simp [caps])
    have hge : 2 ≤ c'0 := hbig_ge2 (c'0, u_0) (by simp)
    simp only [lt_self_iff_false, dif_neg, not_false_eq_true, zero_add, caps, List.getElem_map,
      List.getElem_cons_zero] at h
    omega
  have htail_p := r31p_mk_tail_props rest_big ws hrest_ne hws_len' hcap_rest
  dsimp only at htail_p
  rcases htail_p with ⟨htail_len, htail_c0, htail_W, htail_U, htail_hw, htail_ms, htail_sum, htail_tight⟩
  set tail := r31p_mk_tail rest_big ws
  have htail_ne : tail ≠ [] := by intro h0; rw [h0] at htail_len; simp at htail_len; omega
  set L_tail := r31p_tail_len tail
  have hLtail_ge2 : 2 ≤ L_tail := r31p_tail_len_ge2 tail htail_c0
  have hL0_ge4 : 4 ≤ L0 := by omega
  have hLtail_eq : L_tail + c'0 = L0 + 2 + ws.getD 0 0 + 2 * t0 := by omega
  have hLtail_if_t0 : t0 > 0 → L_tail = 2 := by
    intro ht0
    apply htail_tight
    intro i hi
    have h := hws_tight ht0 (i + 1)
      (by simp only [caps, List.length_map, List.length_cons]; omega) (by omega)
    have hge : 2 ≤ rest_big[i].1 := hbig_ge2 rest_big[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
    simp only [Nat.add_sub_cancel, caps, List.getElem_map, List.getElem_cons_succ] at h
    omega
  have hLtail_le_L0 : L_tail ≤ L0 := by
    by_cases ht0 : t0 = 0
    · omega
    · rw [hLtail_if_t0 (by omega)]; omega
  have harith :
      L0 + 2 - L_tail + ws.getD 0 0 + 2 * t0 = c'0 ∧
      (2 * h + ones.length + U_ones + 1 +
        (rest_big.length - 1) + ws.sum + (rest_big.map Prod.snd).sum) + t0 + u_0 = k ∧
      W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum + u_0 = W ∧
      u = (U_ones + (rest_big.map Prod.snd).sum) + u_0 ∧
      (((d0 + 2) + 2 * ((rest_big.length - 1) + ws.sum +
        (rest_big.map Prod.snd).sum)) + 2 * t0) + 2 * u_0 = d := by
    clear hbig_ge2 hbig_sort hfx0 hfy0 hfz0 hoLy0 hoLz0 hxz0 hne0 hy_all0
      hcaps_sort hws_le hws_tight hcap_rest htail_c0 htail_ms htail_tight hLtail_if_t0
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  rcases harith with ⟨hc0_eq, hk_tot, hW_tot, hu_tot, hdim_arith⟩
  -- Step 1: split tail off u0's z-cycle
  let p_split : Fin d0 := if t0 > 0 then (z0 ^ 3) u0 else z0 u0
  have hsc_up : z0.SameCycle u0 p_split := by
    dsimp only [p_split]
    split_ifs
    · exact sameCycle_of_nat_pow rfl
    · exact ⟨1, by simp⟩
  have hoLz0_p : oL z0 p_split = L0 := by
    rw [← oL_of_sameCycle hsc_up, hoLz0]
  have hoLy0_p : oL y0 p_split = W0 := by
    rw [← oL_of_sameCycle (hy_all0 p_split hsc_up), hoLy0]
  have hy_same_sp : y0.SameCycle p_split ((z0 ^ (L_tail - 1)) p_split) := by
    have h1 : y0.SameCycle u0 p_split := hy_all0 p_split hsc_up
    have h2 : y0.SameCycle u0 ((z0 ^ (L_tail - 1)) p_split) :=
      hy_all0 ((z0 ^ (L_tail - 1)) p_split) (hsc_up.trans (sameCycle_of_nat_pow rfl))
    exact h1.symm.trans h2
  have hLtail_ge1 : 1 ≤ L_tail := Nat.le_trans (by decide : 1 ≤ 2) hLtail_ge2
  have hLtail_le_p1 : L_tail ≤ oL z0 p_split + 1 := by
    rw [hoLz0_p]; exact Nat.le_succ_of_le hLtail_le_L0
  rcases r31p_insert_x2_split_z_aux hxyz0 htr0 p_split L_tail hLtail_ge1 hLtail_le_p1 hy_same_sp with
    ⟨x1, y1, z1, ι1, a1, b1, hxyz1, htr1, hab1, hxa1, hxb1, hfx1, hfy1, hfz1, hns1_ab,
      hoLz1_a, hoLz1_b, hypa1, hypb1, hoya1, _, _, hzb1_arc, hx1_p, hy1_s, _, hz1_n,
      hcover1, hne1_ab, _⟩
  rw [hoLz0_p] at hfz1 hoLz1_b hzb1_arc
  rw [hoLy0_p] at hfy1 hoya1
  have hper0 := (r31p_pow_inj_and_period z0 u0).1
  rw [hoLz0] at hper0
  have hL0_pos : 0 < L0 := Nat.lt_of_lt_of_le (by decide : 0 < 4) hL0_ge4
  have hL0_sub1_add1 : L0 - 1 + 1 = L0 := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 4) hL0_ge4)
  have hL0_sub3_add3 : L0 - 3 + 3 = L0 := Nat.sub_add_cancel (Nat.le_trans (by decide : 3 ≤ 4) hL0_ge4)
  have hz1_bu0 : z1.SameCycle b1 (ι1 u0) := by
    by_cases ht0 : t0 > 0
    · have hL2 : L_tail = 2 := hLtail_if_t0 ht0
      have hp_eq : p_split = (z0 ^ 3) u0 := by simp [p_split, ht0]
      have hpow : (z0 ^ (L0 - 3)) p_split = u0 := by
        rw [hp_eq, ← Perm.mul_apply, ← pow_add, hL0_sub3_add3, hper0]
      have h1 : L_tail - 1 ≤ L0 - 3 := by rw [hL2]; exact Nat.le_sub_of_add_le hL0_ge4
      have h2 : L0 - 3 < L0 := Nat.sub_lt hL0_pos (by decide : 0 < 3)
      have h := hzb1_arc (L0 - 3) h1 h2
      rwa [hpow] at h
    · have hp_eq : p_split = z0 u0 := by simp [p_split, ht0]
      have hpow : (z0 ^ (L0 - 1)) p_split = u0 := by
        rw [hp_eq, ← Perm.mul_apply, ← pow_succ, hL0_sub1_add1, hper0]
      have h := hzb1_arc (L0 - 1) (Nat.sub_le_sub_right hLtail_le_L0 1) (Nat.sub_lt hL0_pos Nat.one_pos)
      rwa [hpow] at h
  have hz1_bxu0 : t0 > 0 → z1.SameCycle b1 (ι1 (x0 u0)) := by
    intro ht0
    have hp_eq : p_split = (z0 ^ 3) u0 := by simp [p_split, ht0]
    have hexp : L0 - 1 + 3 = 2 + L0 := by
      calc L0 - 1 + 3 = (L0 - 1 + 1) + 2 := rfl
        _ = L0 + 2 := by rw [hL0_sub1_add1]
        _ = 2 + L0 := Nat.add_comm L0 2
    have hpow : (z0 ^ (L0 - 1)) p_split = x0 u0 := by
      rw [hp_eq, ← Perm.mul_apply, ← pow_add, hexp, pow_add, Perm.mul_apply, hper0, hxz0]
      simp [pow_two, Perm.mul_apply]
    have h := hzb1_arc (L0 - 1) (Nat.sub_le_sub_right hLtail_le_L0 1) (Nat.sub_lt hL0_pos Nat.one_pos)
    rwa [hpow] at h
  have hy1_all_a : ∀ w : Fin (d0 + 2), z1.SameCycle a1 w → y1.SameCycle a1 w := by
    intro w hw
    rcases hcover1 w with rfl | rfl | ⟨v, rfl⟩
    · exact SameCycle.refl _ _
    · exact absurd hw hns1_ab
    · have hzv : z0.SameCycle p_split v := by
        by_contra hnv
        exact (hz1_n v hnv).1 hw
      have hyv : y0.SameCycle p_split v :=
        (hy_all0 p_split hsc_up).symm.trans (hy_all0 v (hsc_up.trans hzv))
      exact hypa1.symm.trans (hy1_s v hyv).1
  have hnx1_au0 : ¬ x1.SameCycle a1 (ι1 u0) := by
    intro hsc
    rcases (r31p_sameCycle_of_two_cycle hab1 hxa1 hxb1 (ι1 u0)).mp hsc with h1 | h2
    · exact (hne1_ab u0).1 h1
    · exact (hne1_ab u0).2 h2
  -- Step 2: build path on tail starting at a1
  have hx1_a_ne : x1 a1 ≠ a1 := by rw [hxa1]; exact hab1.symm
  have hz1_diff_a : ¬ z1.SameCycle a1 (x1 a1) := by rw [hxa1]; exact hns1_ab
  rcases r31p_build_H1_path hxyz1 htr1 a1 tail htail_ne htail_c0 hx1_a_ne hz1_diff_a
    hoLz1_a hy1_all_a with
    ⟨x2, y2, z2, ι2, hxyz2, htr2, hfx2, hfy2, hfz2, _, _, hy2_s, hx2_n, hz2_sb, _⟩
  rw [hxa1] at hfz2 hz2_sb
  rw [hoLz1_b, htail_hw] at hfz2 hz2_sb
  rw [hoya1] at hfy2 hy2_s
  rw [htail_ms] at hfz2
  set u2 := ι2 (ι1 u0)
  have hz2_u2 := hz2_sb (ι1 u0) hz1_bu0
  have hoLz2_u2 : oL z2 u2 = L0 + 2 - L_tail + ws.getD 0 0 := hz2_u2.2
  have hx2_u2 : x2 u2 = ι2 (ι1 (x0 u0)) := by
    rw [(hx2_n (ι1 u0) hnx1_au0).1, (hx1_p u0).1]
  have hx2_u2_ne : x2 u2 ≠ u2 := by
    rw [hx2_u2]; exact fun h => hne0 (ι1.injective (ι2.injective h))
  have hz2_same_u2 : t0 > 0 → z2.SameCycle u2 (x2 u2) := by
    intro ht0
    rw [hx2_u2]
    exact hz2_u2.1.symm.trans (hz2_sb (ι1 (x0 u0)) (hz1_bxu0 ht0)).1
  have hy1_au0 : y1.SameCycle a1 (ι1 u0) :=
    hypa1.symm.trans (hy1_s u0 (hy_all0 p_split hsc_up).symm).1
  have hoLy2_u2 : oL y2 u2 = W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum := by
    rw [(hy2_s (ι1 u0) hy1_au0).2, htail_len, htail_U]
  -- Simplify cycle types of x2, y2, z2
  have hfx2' : fullCycleType x2 =
      Multiset.replicate (2 * h + ones.length + U_ones + 1 +
        (rest_big.length - 1) + ws.sum + (rest_big.map Prod.snd).sum) 2 +
      Multiset.replicate s 1 := by
    rw [hfx2, hfx1, hfx0]
    have hsum_k : 2 * h + ones.length + U_ones + 1 + (rest_big.length - 1) + ws.sum +
        (rest_big.map Prod.snd).sum =
        (2 * h + ones.length + U_ones) + 1 +
        ((tail.length - 1) + r31p_tail_Wsum tail + r31p_tail_Usum tail) := by
      rw [htail_len, htail_W, htail_U]; omega
    conv_rhs =>
      rw [hsum_k, Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_one]
    ac_rfl
  have hfy2' : fullCycleType y2 =
      (W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum) ::ₘ
      (Multiset.replicate ws.sum 2 +
        Multiset.replicate (U_ones + (rest_big.map Prod.snd).sum) 1) := by
    have hfy1' : fullCycleType y1 = (W0 + 2) ::ₘ Multiset.replicate U_ones 1 := by
      rw [hfy0, ← multiset_add_singleton] at hfy1
      have h1 : fullCycleType y1 + {W0} =
          (Multiset.replicate U_ones 1 + {W0 + 2}) + {W0} := by
        calc fullCycleType y1 + {W0}
            = Multiset.replicate U_ones 1 + {W0} + {W0 + 2} := hfy1
          _ = (Multiset.replicate U_ones 1 + {W0 + 2}) + {W0} := by ac_rfl
      rw [add_right_cancel h1, multiset_add_singleton]
    rw [hfy1', ← multiset_add_singleton] at hfy2
    have h2 : fullCycleType y2 + {W0 + 2} =
        ((Multiset.replicate (r31p_tail_Wsum tail) 2 +
          (Multiset.replicate U_ones 1 + Multiset.replicate (r31p_tail_Usum tail) 1)) +
          {W0 + 2 + 2 * (tail.length - 1) + r31p_tail_Usum tail}) + {W0 + 2} := by
      calc fullCycleType y2 + {W0 + 2}
          = Multiset.replicate U_ones 1 + {W0 + 2} +
              {W0 + 2 + 2 * (tail.length - 1) + r31p_tail_Usum tail} +
              Multiset.replicate (r31p_tail_Wsum tail) 2 +
              Multiset.replicate (r31p_tail_Usum tail) 1 := hfy2
        _ = _ := by ac_rfl
    have h3 := add_right_cancel h2
    rw [h3]
    rw [htail_len, htail_W, htail_U, ← Multiset.replicate_add, multiset_add_singleton]
  have hfz2' : fullCycleType z2 =
      (L0 + 2 - L_tail + ws.getD 0 0) ::ₘ
        ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
          (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) := by
    rw [hfz0, ← multiset_add_singleton] at hfz1
    have hfz1' : fullCycleType z1 =
        (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {L_tail, L0 + 2 - L_tail} := by
      have h1 : fullCycleType z1 + {L0} =
          ((ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {L_tail, L0 + 2 - L_tail}) + {L0} := by
        calc fullCycleType z1 + {L0}
            = (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {L0} + {L_tail, L0 + 2 - L_tail} := hfz1
          _ = _ := by ac_rfl
      exact add_right_cancel h1
    rw [hfz1'] at hfz2
    have h2 : fullCycleType z2 + {L_tail, L0 + 2 - L_tail} =
        (((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
          (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) +
          {L0 + 2 - L_tail + ws.getD 0 0}) + {L_tail, L0 + 2 - L_tail} := by
      calc fullCycleType z2 + {L_tail, L0 + 2 - L_tail}
          = (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {L_tail, L0 + 2 - L_tail} +
              (rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
              {L0 + 2 - L_tail + ws.getD 0 0} := hfz2
        _ = _ := by ac_rfl
    rw [add_right_cancel h2, multiset_add_singleton]
  -- Step 3: apply t0 self-loops on u2
  rcases r31p_subdiv_same_or_zero hxyz2 htr2 u2 hx2_u2_ne t0 hz2_same_u2 with
    ⟨x3, y3, z3, u3, hxyz3, htr3, hfx3, hfy3, hfz3_raw, hoLy3, hoLz3_raw⟩
  have hfz3 : fullCycleType z3 = c'0 ::ₘ
      ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
        (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) := by
    rw [hoLz2_u2, hfz2', ← multiset_add_singleton] at hfz3_raw
    have h1 : fullCycleType z3 + {L0 + 2 - L_tail + ws.getD 0 0} =
        (((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
          (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) +
          {L0 + 2 - L_tail + ws.getD 0 0 + 2 * t0}) +
          {L0 + 2 - L_tail + ws.getD 0 0} := by
      calc fullCycleType z3 + {L0 + 2 - L_tail + ws.getD 0 0}
          = ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
              (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) +
              {L0 + 2 - L_tail + ws.getD 0 0} +
              {L0 + 2 - L_tail + ws.getD 0 0 + 2 * t0} := hfz3_raw
        _ = _ := by ac_rfl
    rw [add_right_cancel h1, hc0_eq, multiset_add_singleton]
  have hoLz3 : oL z3 u3 = c'0 := by rw [hoLz3_raw, hoLz2_u2, hc0_eq]
  -- Step 4: apply u_0 glue_E1s on u3
  rcases r31p_glue_E1_iter hxyz3 htr3 u3 u_0 with
    ⟨x4, y4, z4, _, hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _, _, _, _⟩
  have hdim_eq : (((d0 + 2) + 2 * ((tail.length - 1) + r31p_tail_Wsum tail + r31p_tail_Usum tail)) +
      2 * t0) + 2 * u_0 = d := by
    rw [htail_len, htail_W, htail_U]
    exact hdim_arith
  have hreal : ∃ x y z : Perm (Fin ((((d0 + 2) + 2 * ((tail.length - 1) + r31p_tail_Wsum tail +
        r31p_tail_Usum tail)) + 2 * t0) + 2 * u_0)),
      fullCycleType x = Multiset.replicate k 2 + Multiset.replicate s 1 ∧
      fullCycleType y = W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1) ∧
      fullCycleType z =
        (((c'0, u_0) :: rest_big).map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
        (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
    refine ⟨x4, y4, z4, ?_, ?_, ?_, hxyz4, htr4⟩
    · rw [hfx4, hfx3, hfx2']
      conv_rhs => rw [← hk_tot, Multiset.replicate_add, Multiset.replicate_add]
      ac_rfl
    · rw [hoLy3, hoLy2_u2] at hfy4
      rw [hfy3, hfy2', ← multiset_add_singleton] at hfy4
      have hb2_rep : Multiset.replicate b2 2 =
          Multiset.replicate ws.sum 2 + Multiset.replicate t0 2 := by
        rw [← hws_sum, Multiset.replicate_add]
      have hu_rep : Multiset.replicate u 1 =
          Multiset.replicate (U_ones + (rest_big.map Prod.snd).sum) 1 +
            Multiset.replicate u_0 1 := by
        rw [hu_tot, Multiset.replicate_add]
      have h1 : fullCycleType y4 + {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum} =
          ((Multiset.replicate ws.sum 2 + Multiset.replicate t0 2) +
            (Multiset.replicate (U_ones + (rest_big.map Prod.snd).sum) 1 +
              Multiset.replicate u_0 1) +
            {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum + u_0}) +
          {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum} := by
        calc fullCycleType y4 + {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum}
            = (Multiset.replicate ws.sum 2 +
                Multiset.replicate (U_ones + (rest_big.map Prod.snd).sum) 1) +
                {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum} +
                Multiset.replicate t0 2 +
                {W0 + 2 + 2 * (rest_big.length - 1) + (rest_big.map Prod.snd).sum + u_0} +
                Multiset.replicate u_0 1 := hfy4
          _ = _ := by ac_rfl
      rw [add_right_cancel h1, ← hb2_rep, ← hu_rep, hW_tot, multiset_add_singleton]
    · rw [hoLz3, hfz3, ← multiset_add_singleton] at hfz4
      have h1 : fullCycleType z4 + {c'0} =
          (((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
            (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) + {c'0 + 2 * u_0}) + {c'0} := by
        calc fullCycleType z4 + {c'0}
            = ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
                (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) + {c'0} + {c'0 + 2 * u_0} := hfz4
          _ = _ := by ac_rfl
      rw [add_right_cancel h1, List.map_cons, multiset_coe_cons_eq, ← multiset_add_singleton]
      change ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
          (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)) + {c'0 + 2 * u_0} =
        ((rest_big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) + {c'0 + 2 * u_0}) +
          (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ)
      ac_rfl
  rcases realizable_cast hdim_eq hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩

private lemma r31p_solve_H1 {d h k s W b2 u : ℕ} {c : Multiset ℕ}
    (hh : 1 ≤ h) (hW : 2 ≤ W) (hc_pos : ∀ x ∈ c, 1 ≤ x) (hc_ne : c ≠ 0)
    (hdA : 2 * k + s = d) (hdB : W + 2 * b2 + u = d) (hdC : c.sum = d)
    (hrh : (k + s) + (1 + b2 + u) + c.card = d + 2 - 2 * h) :
    ∃ x y z : Perm (Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = Multiset.replicate k 2 + Multiset.replicate s 1 ∧
      fullCycleType y = W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1) ∧
      fullCycleType z = c := by
  have hc_card_pos : 1 ≤ c.card := Nat.pos_of_ne_zero (fun h0 => hc_ne (Multiset.card_eq_zero.mp h0))
  have h2h_le : 2 * h ≤ d := by omega
  have hk_eq : k + 1 = b2 + u + c.card + 2 * h := by omega
  have hW_eq : W + 2 = 2 * c.card + u + s + 4 * h := by omega
  have hd_eq : d + 2 = 2 * c.card + 2 * b2 + 2 * u + s + 4 * h := by omega
  -- Convert c to a list and peel u copies of 2
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  change ∀ x ∈ L, 1 ≤ x at hc_pos
  have hL_sum : L.sum = d := hdC
  have hL_card : Multiset.card (L : Multiset ℕ) = L.length := rfl
  change 1 ≤ Multiset.card (L : Multiset ℕ) at hc_card_pos
  change k + 1 = b2 + u + Multiset.card (L : Multiset ℕ) + 2 * h at hk_eq
  change W + 2 = 2 * Multiset.card (L : Multiset ℕ) + u + s + 4 * h at hW_eq
  change d + 2 = 2 * Multiset.card (L : Multiset ℕ) + 2 * b2 + 2 * u + s + 4 * h at hd_eq
  rw [hL_card] at hc_card_pos hk_eq hW_eq hd_eq
  have hpeel_bound : u ≤ (L.map (fun x => (x - 1) / 2)).sum := by
    have h2 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) →
        l.sum ≤ 2 * (l.map (fun x => (x - 1) / 2)).sum + 2 * l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        have ha : 1 ≤ a := hl a (by simp)
        have ht := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.sum_cons, List.map_cons, List.length_cons]
        omega
    have h2L := h2 L hc_pos
    omega
  rcases r31p_peel_u L hc_pos u hpeel_bound with ⟨pairs, hp_map, hp_snd, hp_pos⟩
  have hp_len : pairs.length = L.length := by rw [← hp_map, List.length_map]
  have hp_fst_sum : (pairs.map Prod.fst).sum + 2 * u = d := by
    have hsplit : ∀ ps : List (ℕ × ℕ),
        (ps.map (fun p => p.1 + 2 * p.2)).sum = (ps.map Prod.fst).sum + 2 * (ps.map Prod.snd).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons p t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have h1 := hsplit pairs
    rw [hp_map, hL_sum, hp_snd] at h1
    omega
  -- Split pairs into sorted big (>= 2) and ones (= 1)
  let big0 := pairs.filter (fun p => decide (2 ≤ p.1))
  let ones := pairs.filter (fun p => decide (p.1 = 1))
  let big := r31p_sort_pairs big0
  have hperm_all : (big ++ ones).Perm pairs :=
    (List.Perm.append_right ones (r31p_sort_pairs_perm big0)).trans (r31p_filter_split_perm pairs hp_pos)
  have hbig_ge2 : ∀ p ∈ big, 2 ≤ p.1 := by
    intro p hp
    have h0 : p ∈ big0 := (r31p_sort_pairs_perm big0).subset hp
    simpa [big0] using (List.mem_filter.mp h0).2
  have hones_eq1 : ∀ p ∈ ones, p.1 = 1 := by
    intro p hp
    simpa [ones] using (List.mem_filter.mp hp).2
  have hbig_sort : big.Pairwise (fun p q => p.1 ≥ q.1) := r31p_sort_pairs_pairwise big0
  have hlen_split : big.length + ones.length = L.length := by
    rw [← List.length_append, hperm_all.length_eq, hp_len]
  have hsnd_split : (big.map Prod.snd).sum + (ones.map Prod.snd).sum = u := by
    rw [← List.sum_append, ← List.map_append, (hperm_all.map Prod.snd).sum_eq, hp_snd]
  have hones_fst : (ones.map Prod.fst).sum = ones.length := by
    have haux : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 = 1) → (l.map Prod.fst).sum = l.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons, hl a (by simp),
          ih (fun p hp => hl p (by simp [hp]))]
        omega
    exact haux ones hones_eq1
  have hbig_fst : (big.map Prod.fst).sum + ones.length + 2 * u = d := by
    have h := (hperm_all.map Prod.fst).sum_eq
    rw [List.map_append, List.sum_append, hones_fst] at h
    omega
  have hc_eq_split : (⟦L⟧ : Multiset ℕ) =
      (big.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) +
      (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) := by
    have h1 : ((big ++ ones).map (fun p => p.1 + 2 * p.2)).Perm L := by
      rw [← hp_map]; exact hperm_all.map _
    have h2 : (ones.map (fun p => p.1 + 2 * p.2)) = ones.map (fun p => 1 + 2 * p.2) := by
      refine List.map_congr_left (fun p hp => ?_)
      rw [hones_eq1 p hp]
    change (L : Multiset ℕ) = _
    rw [← Multiset.coe_eq_coe.mpr h1, List.map_append, h2, Multiset.coe_add]
  have hones_us_eq : (ones.map (fun p => 1 + 2 * p.2)) =
      (ones.map Prod.snd).map (fun u => 1 + 2 * u) := by
    rw [List.map_map]; rfl
  -- Check big is nonempty
  have hbig_ne : big ≠ [] := by
    intro hnil
    rw [hnil] at hlen_split hbig_fst
    simp at hlen_split hbig_fst
    omega
  -- Start from M_base(h, s) and peel all ones
  rcases r31p_base_H1 h s hh with ⟨xb, yb, zb, ub, hxyzb, htrb, hfxb, hfyb, hfzb, hxzb, hneb, hxxb⟩
  have hoLyb : oL yb ub = 4 * h + s := oL_eq_of_fullCycleType_singleton hfyb ub
  have hoLzb : oL zb ub = 4 * h + s := oL_eq_of_fullCycleType_singleton hfzb ub
  have hy_all_b : ∀ v : Fin (4 * h + s), zb.SameCycle ub v → yb.SameCycle ub v := by
    intro v _
    have hcard : (orbSet yb ub).card = Fintype.card (Fin (4 * h + s)) := by
      rw [Fintype.card_fin]; exact hoLyb
    have huniv : orbSet yb ub = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact mem_orbSet.mp (by rw [huniv]; exact Finset.mem_univ v)
  let us_ones := ones.map Prod.snd
  rcases r31p_peel_ones hxyzb htrb ub (by omega) hxzb hneb hxxb hy_all_b us_ones with
    ⟨x0, y0, z0, u0, hxyz0, htr0, hfx0, hfy0, hfz0, hoLy0, hoLz0, hxz0, hne0, _, hy_all0⟩
  have hus_len : us_ones.length = ones.length := List.length_map _
  have hus_sum : us_ones.sum = (ones.map Prod.snd).sum := rfl
  have hfx0' : fullCycleType x0 =
      Multiset.replicate (2 * h + ones.length + (ones.map Prod.snd).sum) 2 +
        Multiset.replicate s 1 := by
    rw [hfx0, hfxb, hus_len, hus_sum]
    have hcomb : Multiset.replicate (2 * h) 2 + Multiset.replicate s 1 +
        Multiset.replicate (ones.length + (ones.map Prod.snd).sum) 2 =
        (Multiset.replicate (2 * h) 2 +
          Multiset.replicate (ones.length + (ones.map Prod.snd).sum) 2) +
          Multiset.replicate s 1 := by ac_rfl
    rw [hcomb, ← Multiset.replicate_add]
    congr 2; omega
  have hfy0' : fullCycleType y0 =
      (4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum) ::ₘ
        Multiset.replicate (ones.map Prod.snd).sum 1 := by
    rw [hoLyb, hfyb] at hfy0
    have h1 : fullCycleType y0 + {4 * h + s} =
        ({4 * h + s + 2 * us_ones.length + us_ones.sum} + Multiset.replicate us_ones.sum 1) +
          {4 * h + s} := by
      calc fullCycleType y0 + {4 * h + s}
          = {4 * h + s} + {4 * h + s + 2 * us_ones.length + us_ones.sum} +
              Multiset.replicate us_ones.sum 1 := hfy0
        _ = _ := by ac_rfl
    have h2 := add_right_cancel h1
    rw [h2, hus_len, hus_sum, add_comm, multiset_add_singleton]
  have hfz0' : fullCycleType z0 =
      (4 * h + s + ones.length) ::ₘ (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) := by
    rw [hoLzb, hfzb] at hfz0
    have h1 : fullCycleType z0 + {4 * h + s} =
        ({4 * h + s + us_ones.length} + (us_ones.map (fun u => 1 + 2 * u) : Multiset ℕ)) +
          {4 * h + s} := by
      calc fullCycleType z0 + {4 * h + s}
          = {4 * h + s} + {4 * h + s + us_ones.length} +
              (us_ones.map (fun u => 1 + 2 * u) : Multiset ℕ) := hfz0
        _ = _ := by ac_rfl
    have h2 := add_right_cancel h1
    rw [h2, hus_len, ← hones_us_eq, add_comm, multiset_add_singleton]
  have hoLy0' : oL y0 u0 = 4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum := by
    rw [hoLy0, hoLyb, hus_len, hus_sum]
  have hoLz0' : oL z0 u0 = 4 * h + s + ones.length := by
    rw [hoLz0, hoLzb, hus_len]
  -- Split on big = [(c'0, u_0)] (r = 1) vs big = (c'0, u_0) :: b1 :: bs (r >= 2)
  cases hbig_eq : big with
  | nil => exact absurd hbig_eq hbig_ne
  | cons b0 rest_big =>
    rcases b0 with ⟨c'0, u_0⟩
    rw [hbig_eq] at hlen_split hsnd_split hbig_fst hc_eq_split hbig_ge2 hbig_sort
    cases rest_big with
    | nil =>
      -- Case r = 1: apply b2 self-loops on u0, then u_0 glue_E1s on u0
      have hz0_same : z0.SameCycle u0 (x0 u0) := by
        rw [hxz0]; exact ⟨2, by simp [pow_two, Perm.mul_apply]⟩
      rcases r31p_subdiv_x_any_y2_same_iter hxyz0 htr0 u0 hne0 hz0_same b2 with
        ⟨x1, y1, z1, ι1, _, hxyz1, htr1, hfx1, hfy1, hfz1, hoLz1, hy1_p, _, _, _, _⟩
      rcases r31p_glue_E1_iter hxyz1 htr1 (ι1 u0) u_0 with
        ⟨x2, y2, z2, _, hxyz2, htr2, hfx2, hfy2, hfz2, _, _, _, _, _, _, _⟩
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero] at hlen_split hsnd_split hbig_fst
      have hdim_eq : ((4 * h + s + 2 * us_ones.length + 2 * us_ones.sum) + 2 * b2) + 2 * u_0 = d := by
        rw [hus_len, hus_sum]; omega
      have hreal : ∃ x y z : Perm (Fin (((4 * h + s + 2 * us_ones.length + 2 * us_ones.sum) +
            2 * b2) + 2 * u_0)),
          fullCycleType x = Multiset.replicate k 2 + Multiset.replicate s 1 ∧
          fullCycleType y = W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1) ∧
          fullCycleType z = ⟦L⟧ ∧
          x * y * z = 1 ∧ Transitive x y z := by
        refine ⟨x2, y2, z2, ?_, ?_, ?_, hxyz2, htr2⟩
        · rw [hfx2, hfx1, hfx0']
          have hsum_k : (2 * h + ones.length + (ones.map Prod.snd).sum) + b2 + u_0 = k := by omega
          conv_rhs => rw [← hsum_k, Multiset.replicate_add, Multiset.replicate_add]
          ac_rfl
        · rw [(hy1_p u0).1, hoLy0'] at hfy2
          rw [hfy1, hfy0', ← multiset_add_singleton] at hfy2
          have hW1 : 4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum + u_0 = W := by omega
          have hu1 : Multiset.replicate u 1 =
              Multiset.replicate (ones.map Prod.snd).sum 1 + Multiset.replicate u_0 1 := by
            rw [show u = (ones.map Prod.snd).sum + u_0 by omega, Multiset.replicate_add]
          have hsum : fullCycleType y2 + {4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum} =
              (W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1)) +
                {4 * h + s + 2 * ones.length + (ones.map Prod.snd).sum} := by
            rw [hfy2, hW1, hu1, ← multiset_add_singleton]; ac_rfl
          exact add_right_cancel hsum
        · rw [hoLz1, hoLz0'] at hfz2
          rw [hoLz0', hfz0', ← multiset_add_singleton] at hfz1
          have hfz1' : fullCycleType z1 =
              (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {4 * h + s + ones.length + 2 * b2} := by
            have h1 : fullCycleType z1 + {4 * h + s + ones.length} =
                ((ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) +
                  {4 * h + s + ones.length + 2 * b2}) + {4 * h + s + ones.length} := by
              calc fullCycleType z1 + {4 * h + s + ones.length}
                  = (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) + {4 * h + s + ones.length} +
                      {4 * h + s + ones.length + 2 * b2} := hfz1
                _ = _ := by ac_rfl
            exact add_right_cancel h1
          rw [hfz1'] at hfz2
          have hfz2' : fullCycleType z2 =
              (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) +
                {4 * h + s + ones.length + 2 * b2 + 2 * u_0} := by
            have h1 : fullCycleType z2 + {4 * h + s + ones.length + 2 * b2} =
                ((ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) +
                  {4 * h + s + ones.length + 2 * b2 + 2 * u_0}) +
                  {4 * h + s + ones.length + 2 * b2} := by
              calc fullCycleType z2 + {4 * h + s + ones.length + 2 * b2}
                  = (ones.map (fun p => 1 + 2 * p.2) : Multiset ℕ) +
                      {4 * h + s + ones.length + 2 * b2} +
                      {4 * h + s + ones.length + 2 * b2 + 2 * u_0} := hfz2
                _ = _ := by ac_rfl
            exact add_right_cancel h1
          rw [hfz2', hc_eq_split]
          simp only [List.map_cons, List.map_nil, multiset_coe_cons_eq, Multiset.coe_nil,
            ← multiset_add_singleton, zero_add]
          have hc0_eq : 4 * h + s + ones.length + 2 * b2 + 2 * u_0 = c'0 + 2 * u_0 := by omega
          rw [hc0_eq, add_comm]
      rcases realizable_cast hdim_eq hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
    | cons b1 bs =>
      -- Case r >= 2: delegate to r31p_solve_H1_ge2
      rw [hc_eq_split]
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen_split hsnd_split hbig_fst
      exact r31p_solve_H1_ge2 u0 hxyz0 htr0 c'0 u_0 (b1 :: bs) ones (List.cons_ne_nil _ _)
        hbig_ge2 hbig_sort (by rw [hus_len, hus_sum]) hfx0' hfy0' hfz0' hoLy0' hoLz0'
        hxz0 hne0 hy_all0 hh
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (by simp only [List.map_cons, List.sum_cons]; omega)
        (by simp only [List.map_cons, List.sum_cons]; omega)

private lemma r31_multiset_eq_rep21 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 1 ≤ x) (hr3 : (m.filter (3 ≤ ·)).card = 0) :
    m = Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 1) 1 := by
  have hfilt0 : m.filter (3 ≤ ·) = 0 := Multiset.card_eq_zero.mp hr3
  ext x
  by_cases hx1 : x = 1
  · subst hx1; simp [Multiset.count_add, Multiset.count_replicate]
  · by_cases hx2 : x = 2
    · subst hx2; simp [Multiset.count_add, Multiset.count_replicate]
    · simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hx1, Ne.symm hx2, ↓reduceIte, add_zero]
      apply Multiset.count_eq_zero.mpr
      intro hxm
      have h1 := hpos x hxm
      have h3 : 3 ≤ x := by omega
      have hmem : x ∈ m.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hxm, h3⟩
      rw [hfilt0] at hmem
      exact Multiset.notMem_zero x hmem

private lemma r31_multiset_eq_W_rep21 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 1 ≤ x) (hr3 : (m.filter (3 ≤ ·)).card = 1) :
    ∃ W, 3 ≤ W ∧ m = W ::ₘ (Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 1) 1) := by
  obtain ⟨W, hW_eq⟩ := Multiset.card_eq_one.mp hr3
  have hW_mem : W ∈ m.filter (3 ≤ ·) := by rw [hW_eq]; simp
  obtain ⟨hWm, hW3⟩ := Multiset.mem_filter.mp hW_mem
  have hm_cons : W ::ₘ m.erase W = m := Multiset.cons_erase hWm
  have hfilt_cons : m.filter (3 ≤ ·) = W ::ₘ (m.erase W).filter (3 ≤ ·) := by
    conv_lhs => rw [← hm_cons]
    exact Multiset.filter_cons_of_pos _ hW3
  have herase_r3 : ((m.erase W).filter (3 ≤ ·)).card = 0 := by
    have hcard : (m.filter (3 ≤ ·)).card = ((m.erase W).filter (3 ≤ ·)).card + 1 := by
      rw [hfilt_cons, Multiset.card_cons]
    omega
  have herase_pos : ∀ x ∈ m.erase W, 1 ≤ x := fun x hx => hpos x (Multiset.mem_of_mem_erase hx)
  have herase_eq := r31_multiset_eq_rep21 herase_pos herase_r3
  have hne2 : (2 : ℕ) ≠ W := by omega
  have hne1 : (1 : ℕ) ≠ W := by omega
  rw [Multiset.count_erase_of_ne hne2, Multiset.count_erase_of_ne hne1] at herase_eq
  refine ⟨W, hW3, ?_⟩
  conv_lhs => rw [← hm_cons, herase_eq]

private lemma r31_branch_pos_ne {d : ℕ} {m : Multiset ℕ} (hd : 1 ≤ d) (hm : Branch d m) :
    m.sum = d ∧ (∀ x ∈ m, 1 ≤ x) ∧ m ≠ 0 := by
  refine ⟨hm.2.1, fun x hx => hm.1 x hx, ?_⟩
  intro h0
  have hsum := hm.2.1
  rw [h0, Multiset.sum_zero] at hsum
  omega

private lemma r31_solve_H1_of_r3_le1 {d h : ℕ} {a b c : Multiset ℕ}
    (hh : 1 ≤ h) (hd9 : 9 ≤ d) (hdeg : 7 + 2 * h ≤ d)
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (hrh : a.card + b.card + c.card + 2 * h = d + 2)
    (hrb3 : 3 ≤ (b.filter (2 ≤ ·)).card)
    (har3 : (a.filter (3 ≤ ·)).card = 0)
    (hbr3 : (b.filter (3 ≤ ·)).card ≤ 1) :
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ⟨ha_sum, ha_pos, _⟩ := r31_branch_pos_ne (by omega : 1 ≤ d) ha
  have ⟨hb_sum, hb_pos, _⟩ := r31_branch_pos_ne (by omega : 1 ≤ d) hb
  have ⟨hc_sum, hc_pos, hc_ne⟩ := r31_branch_pos_ne (by omega : 1 ≤ d) hc
  have ha_eq := r31_multiset_eq_rep21 ha_pos har3
  have ha_sum_eq : 2 * a.count 2 + a.count 1 = d := by
    have h1 := ha_sum
    rw [ha_eq, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at h1
    simp only [smul_eq_mul, mul_one] at h1
    omega
  have ha_card_eq : a.card = a.count 2 + a.count 1 := by
    conv_lhs => rw [ha_eq]
    simp [Multiset.card_add, Multiset.card_replicate]
  obtain ⟨W, b2, u, hW2, hb_eq⟩ :
      ∃ W b2 u, 2 ≤ W ∧ b = W ::ₘ (Multiset.replicate b2 2 + Multiset.replicate u 1) := by
    by_cases hbr0 : (b.filter (3 ≤ ·)).card = 0
    · have hb_rep := r31_multiset_eq_rep21 hb_pos hbr0
      have hb2_pos : 1 ≤ b.count 2 := by
        have hle : (b.filter (2 ≤ ·)).card ≤ b.count 2 := by
          have hsub : b.filter (2 ≤ ·) ≤ Multiset.replicate (b.count 2) 2 := by
            conv_lhs => rw [hb_rep]
            rw [Multiset.filter_add]
            have h1 : (Multiset.replicate (b.count 1) 1).filter (2 ≤ ·) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro x hx
              rw [Multiset.mem_replicate] at hx
              omega
            rw [h1, add_zero]
            exact Multiset.filter_le _ _
          simpa [Multiset.card_replicate] using Multiset.card_le_card hsub
        omega
      refine ⟨2, b.count 2 - 1, b.count 1, le_rfl, ?_⟩
      have hrep : Multiset.replicate (b.count 2) 2 = 2 ::ₘ Multiset.replicate (b.count 2 - 1) 2 := by
        have hsucc : b.count 2 = (b.count 2 - 1) + 1 := by omega
        conv_lhs => rw [hsucc]
        rw [Multiset.replicate_succ]
      conv_lhs => rw [hb_rep, hrep, Multiset.cons_add]
    · have hbr1 : (b.filter (3 ≤ ·)).card = 1 := by omega
      obtain ⟨W, hW3, hb_rep⟩ := r31_multiset_eq_W_rep21 hb_pos hbr1
      exact ⟨W, b.count 2, b.count 1, by omega, hb_rep⟩
  have hb_sum_eq : W + 2 * b2 + u = d := by
    have h1 := hb_sum
    rw [hb_eq, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at h1
    simp only [smul_eq_mul, mul_one] at h1
    omega
  have hb_card_eq : b.card = 1 + b2 + u := by
    conv_lhs => rw [hb_eq]
    simp [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    omega
  have hrh' : (a.count 2 + a.count 1) + (1 + b2 + u) + c.card = d + 2 - 2 * h := by
    omega
  obtain ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩ :=
    r31p_solve_H1 hh hW2 hc_pos hc_ne ha_sum_eq hb_sum_eq hc_sum hrh'
  exact ⟨x, y, z, hfx.trans ha_eq.symm, hfy.trans hb_eq.symm, hfz, hxyz, htr⟩

/-- Residual `r3(a) = 0`, `2 <= r3(b)`, `2 <= r3(c)`, `h = 1`, `2 in b or 2 in c`. -/
def H1 : Prop :=
 ∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
   3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
   ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   (a.filter (3≤ ·)).card=0 →
   2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card → h=1 → (2 ∈ b∨2 ∈ c) →
   ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧(B.filter (2≤ ·)).card=3 ∧
     ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
     ∃ u1≤ B.count 1,∃ k2,1≤ k2 ∧ ∃ M D ep eq:Multiset ℕ,
     let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
     let rs:=ep.sum - ep.card+(eq.sum - eq.card);
     ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u2=k2∧M.sum=p0+q+u2∧2 * k2+r2=M.sum ∧
     rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2 * cf.card ∧
     (cf.filter Odd).card+2 * (dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
     cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
     ((D=0∧3≤ p∧p0=p - 1∧k2 < a.count 2∧r2≤ a.count 1 ∧
       ∃ V ∈ C,∃ v2 < V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
      (p0=p∧k2+2≤ a.count 2∧2≤ r2∧r2≤ a.count 1+2 ∧
       4≤ W1∧W1+u1=2 * (a.count 2 - 2 - k2)+(a.count 1+4 - r2) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,
       2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
       M - D≤ (C.erase V1).erase V2 ∧
       (2≤ h∨r2 < a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))) →
   ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

/-- Residual `r3(a) = 0`, `2 <= r3(b)`, `2 <= r3(c)`, `h = 1`, `2 notin b` and `2 notin c`. -/
def H2 : Prop :=
 ∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
   3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
   ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   (a.filter (3≤ ·)).card=0 →
   2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card → h=1 → 2 ∉ b→ 2 ∉ c →
   ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧(B.filter (2≤ ·)).card=3 ∧
     ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
     ∃ u1≤ B.count 1,∃ k2,1≤ k2 ∧ ∃ M D ep eq:Multiset ℕ,
     let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
     let rs:=ep.sum - ep.card+(eq.sum - eq.card);
     ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u2=k2∧M.sum=p0+q+u2∧2 * k2+r2=M.sum ∧
     rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2 * cf.card ∧
     (cf.filter Odd).card+2 * (dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
     cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
     ((D=0∧3≤ p∧p0=p - 1∧k2 < a.count 2∧r2≤ a.count 1 ∧
       ∃ V ∈ C,∃ v2 < V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
      (p0=p∧k2+2≤ a.count 2∧2≤ r2∧r2≤ a.count 1+2 ∧
       4≤ W1∧W1+u1=2 * (a.count 2 - 2 - k2)+(a.count 1+4 - r2) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,
       2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
       M - D≤ (C.erase V1).erase V2 ∧
       (2≤ h∨r2 < a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))) →
   ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

/-- Residual `r3(a) = 0`, `2 <= r3(b)`, `2 <= r3(c)`, `2 <= h`. -/
def H3 : Prop :=
 ∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
   3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
   ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   (a.filter (3≤ ·)).card=0 →
   2≤ (b.filter (3≤ ·)).card→ 2≤ (c.filter (3≤ ·)).card → 2≤ h →
   ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧(B.filter (2≤ ·)).card=3 ∧
     ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
     ∃ u1≤ B.count 1,∃ k2,1≤ k2 ∧ ∃ M D ep eq:Multiset ℕ,
     let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
     let rs:=ep.sum - ep.card+(eq.sum - eq.card);
     ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u2=k2∧M.sum=p0+q+u2∧2 * k2+r2=M.sum ∧
     rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2 * cf.card ∧
     (cf.filter Odd).card+2 * (dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
     cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
     ((D=0∧3≤ p∧p0=p - 1∧k2 < a.count 2∧r2≤ a.count 1 ∧
       ∃ V ∈ C,∃ v2 < V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
      (p0=p∧k2+2≤ a.count 2∧2≤ r2∧r2≤ a.count 1+2 ∧
       4≤ W1∧W1+u1=2 * (a.count 2 - 2 - k2)+(a.count 1+4 - r2) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,
       2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
       M - D≤ (C.erase V1).erase V2 ∧
       (2≤ h∨r2 < a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))) →
   ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z

theorem main :
    H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro hh1 hh2 hh3 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hndt
  by_cases hbr : (b.filter (3 ≤ ·)).card ≤ 1
  · exact r31_solve_H1_of_r3_le1 hh hd9 hdeg ha hb hc hrh hrb3 har3 hbr
  · by_cases hcr : (c.filter (3 ≤ ·)).card ≤ 1
    · exact realizable_swap_bc (r31_solve_H1_of_r3_le1 hh hd9 hdeg ha hc hb (by omega) hrc3 har3 hcr)
    · have hbr2 : 2 ≤ (b.filter (3 ≤ ·)).card := by omega
      have hcr2 : 2 ≤ (c.filter (3 ≤ ·)).card := by omega
      by_cases hh2_case : 2 ≤ h
      · exact hh3 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh2_case hndt
      · have hh1_eq : h = 1 := by omega
        by_cases h2bc : 2 ∈ b ∨ 2 ∈ c
        · exact hh1 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh1_eq h2bc hndt
        · have h2nb : 2 ∉ b := fun hmem => h2bc (Or.inl hmem)
          have h2nc : 2 ∉ c := fun hmem => h2bc (Or.inr hmem)
          exact hh2 d h hh hd9 hdeg a b c ha hb hc hrh hra3 hrb3 hrc3 hboth1 hlcm har3 hbr2 hcr2 hh1_eq h2nb h2nc hndt

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
