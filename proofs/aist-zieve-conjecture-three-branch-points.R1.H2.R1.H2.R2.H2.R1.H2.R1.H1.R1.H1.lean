import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, q = 3 or generic sBC >= 2)
-- Credit: @pokemonlover1234
--
-- Proves H1.R1.H1 unconditionally for all d >= 12:
-- - q = 3 (3 in a): resolved via five explicit Chain2Hub / 1D-IVT families (F1..F5)
-- plus Orthogonal BowTie elimination of the rigid non-realizable corners (h1_2inA_q3).
-- - 4 <= q <= p, 5 <= p, sB + sC >= 2, non-const+1, non-both-spread-1: resolved with zero
-- Ortho2 / OrthoBowTie exclusions via the unified r_tot = 1 Gap-Controlled Shift engine
-- (h1_r2_gc_super_hi_q, h1_r2_gc_super_lo_q) at f0 = q, together with f0 = p corner
-- closures and ParBowTie bridges for the small-q corners (h1_2inA_generic_sbc2).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1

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

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private lemma ortho_card_eq_count_one_add_ge2 {m : Multiset ℕ} (hpos : ∀ x ∈ m, 1 ≤ x) :
    m.card = m.count 1 + (m.filter (2 ≤ ·)).card := by
  have hpart := Multiset.filter_add_not (fun x : ℕ => 2 ≤ x) m
  have hcard := congrArg Multiset.card hpart
  rw [Multiset.card_add] at hcard
  have hnot : (m.filter (fun x => ¬ 2 ≤ x)).card = m.count 1 := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr (fun x hx => by have := hpos x hx; omega)
  rw [hnot] at hcard
  omega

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

/-- Two-dart tracked constellation for genus-raising BowTie gluing: `u` and `v` lie on distinct
    `x`-cycles (`a₁`, `a₂`) and distinct `z`-cycles (`k₁`, `k₂`). -/

private def HasTwoDarts (d : ℕ) (a b c : Multiset ℕ) (a₁ a₂ k₁ k₂ : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u v : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x u = a₁ ∧ oL x v = a₂ ∧ ¬ x.SameCycle u v ∧
    oL z u = k₁ ∧ oL z v = k₂ ∧ ¬ z.SameCycle u v

private lemma hasTwoDarts_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ} {a₁ a₂ k₁ k₂ : ℕ}
    (ht : HasTwoDarts d a b c a₁ a₂ k₁ k₂) : HasTwoDarts d' a b c a₁ a₂ k₁ k₂ := by
  subst h; exact ht

/-- Genus-raising 2-swap BowTie gluing (`h = h₁ + h₂ + 1`): preserves `B = B₁ + B₂` verbatim,
    merges `(a₁, b₁)` and `(a₂, b₂)` in `A` and `(k₁, l₁)` and `(k₂, l₂)` in `C`, and is
    unconditionally transitive. -/

private lemma bowtie_glue {d₁ d₂ a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ : ℕ}
    {a₁' a₂' B₁ B₂ c₁' c₂' : Multiset ℕ}
    (ht₁ : HasTwoDarts d₁ (a₁ ::ₘ a₂ ::ₘ a₁') B₁ (k₁ ::ₘ k₂ ::ₘ c₁') a₁ a₂ k₁ k₂)
    (ht₂ : HasTwoDarts d₂ (b₁ ::ₘ b₂ ::ₘ a₂') B₂ (l₁ ::ₘ l₂ ::ₘ c₂') b₁ b₂ l₁ l₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = (a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂') ∧
      fullCycleType y = B₁ + B₂ ∧
      fullCycleType z = (k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, v₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁,
    hxu₁, hxv₁, hnx₁, hzu₁, hzv₁, hnz₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, v₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂,
    hxu₂, hxv₂, hnx₂, hzu₂, hzv₂, hnz₂⟩
  let eu₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let ev₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl v₁)
  let eu₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let ev₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let τ₁ := swap eu₁ eu₂
  let τ₂ := swap ev₁ ev₂
  let x0 := permSum x₁ x₂
  let xM := τ₁ * x0
  let x' := τ₂ * xM
  let y' := permSum y₁ y₂
  let z0 := permSum z₁ z₂
  let zM := z0 * τ₁
  let z' := zM * τ₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = τ₂ * (τ₁ * (permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂) * τ₁) * τ₂ := by
          simp only [x', xM, x0, y', z', zM, z0, mul_assoc]
      _ = τ₂ * (τ₁ * permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) * τ₁) * τ₂ := by
          simp only [← permSum_mul]
      _ = 1 := by
          rw [hxyz₁, hxyz₂, permSum_one, mul_one]
          simp only [τ₁, τ₂, swap_mul_self, mul_one]
  -- Cycle type of y'
  have hfy' : fullCycleType y' = B₁ + B₂ := by
    rw [show y' = permSum y₁ y₂ from rfl, permSum_fullCycleType, hfy₁, hfy₂]
  -- Cycle type of x' (2-step left swap merge)
  have hx0_nu : ¬ x0.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr x₁ x₂ u₁ u₂
  have hx0_nv1_u1 : ¬ x0.SameCycle eu₁ ev₁ := fun h => hnx₁ ((permSum_sameCycle_inl x₁ x₂ u₁ v₁).mp h)
  have hx0_nv1_u2 : ¬ x0.SameCycle eu₂ ev₁ := fun h => permSum_not_sameCycle_lr x₁ x₂ v₁ u₂ h.symm
  have hx0_nv2_u1 : ¬ x0.SameCycle eu₁ ev₂ := permSum_not_sameCycle_lr x₁ x₂ u₁ v₂
  have hx0_nv2_u2 : ¬ x0.SameCycle eu₂ ev₂ := fun h => hnx₂ ((permSum_sameCycle_inr x₁ x₂ u₂ v₂).mp h)
  have hxM_nv : ¬ xM.SameCycle ev₁ ev₂ := by
    rw [sameCycle_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2]
    exact permSum_not_sameCycle_lr x₁ x₂ v₁ v₂
  have hxM_ov1 : oL xM ev₁ = a₂ := by
    rw [oL_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2, permSum_oL_inl, hxv₁]
  have hxM_ov2 : oL xM ev₂ = b₂ := by
    rw [oL_swap_mul_other x0 hx0_nv2_u1 hx0_nv2_u2, permSum_oL_inr, hxv₂]
  have hfx' : fullCycleType x' = (a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂') := by
    have hm1 := fullCycleType_swap_mul x0 hx0_nu
    rw [show x0 = permSum x₁ x₂ from rfl, permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr,
      hfx₁, hfx₂, hxu₁, hxu₂] at hm1
    have hfxM : fullCycleType xM = (a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂') := by
      have hc : fullCycleType xM + ({a₁} + {b₁}) =
          ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + ({a₁} + {b₁}) := by
        calc fullCycleType xM + ({a₁} + {b₁})
            = fullCycleType xM + {a₁, b₁} := rfl
          _ = (a₁ ::ₘ a₂ ::ₘ a₁') + (b₁ ::ₘ b₂ ::ₘ a₂') + {a₁ + b₁} := hm1
          _ = ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + ({a₁} + {b₁}) := by
            simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hm2 := fullCycleType_swap_mul xM hxM_nv
    rw [hfxM, hxM_ov1, hxM_ov2] at hm2
    have hc2 : fullCycleType x' + ({a₂} + {b₂}) =
        ((a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂')) + ({a₂} + {b₂}) := by
      calc fullCycleType x' + ({a₂} + {b₂})
          = fullCycleType x' + {a₂, b₂} := rfl
        _ = ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + {a₂ + b₂} := hm2
        _ = ((a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂')) + ({a₂} + {b₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc2
  -- Cycle type of z' (2-step right swap merge)
  have hz0_nu : ¬ z0.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hz0_nv1_u1 : ¬ z0.SameCycle eu₁ ev₁ := fun h => hnz₁ ((permSum_sameCycle_inl z₁ z₂ u₁ v₁).mp h)
  have hz0_nv1_u2 : ¬ z0.SameCycle eu₂ ev₁ := fun h => permSum_not_sameCycle_lr z₁ z₂ v₁ u₂ h.symm
  have hz0_nv2_u1 : ¬ z0.SameCycle eu₁ ev₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ v₂
  have hz0_nv2_u2 : ¬ z0.SameCycle eu₂ ev₂ := fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ v₂).mp h)
  have hzM_nv : ¬ zM.SameCycle ev₁ ev₂ := by
    rw [sameCycle_mul_swap_other z0 hz0_nv1_u1 hz0_nv1_u2]
    exact permSum_not_sameCycle_lr z₁ z₂ v₁ v₂
  have hzM_ov1 : oL zM ev₁ = k₂ := by
    rw [oL_mul_swap_other z0 hz0_nv1_u1 hz0_nv1_u2, permSum_oL_inl, hzv₁]
  have hzM_ov2 : oL zM ev₂ = l₂ := by
    rw [oL_mul_swap_other z0 hz0_nv2_u1 hz0_nv2_u2, permSum_oL_inr, hzv₂]
  have hfz' : fullCycleType z' = (k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂') := by
    have hm1 := fullCycleType_mul_swap z0 hz0_nu
    rw [show z0 = permSum z₁ z₂ from rfl, permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr,
      hfz₁, hfz₂, hzu₁, hzu₂] at hm1
    have hfzM : fullCycleType zM = (k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂') := by
      have hc : fullCycleType zM + ({k₁} + {l₁}) =
          ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + ({k₁} + {l₁}) := by
        calc fullCycleType zM + ({k₁} + {l₁})
            = fullCycleType zM + {k₁, l₁} := rfl
          _ = (k₁ ::ₘ k₂ ::ₘ c₁') + (l₁ ::ₘ l₂ ::ₘ c₂') + {k₁ + l₁} := hm1
          _ = ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + ({k₁} + {l₁}) := by
            simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hm2 := fullCycleType_mul_swap zM hzM_nv
    rw [hfzM, hzM_ov1, hzM_ov2] at hm2
    have hc2 : fullCycleType z' + ({k₂} + {l₂}) =
        ((k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂')) + ({k₂} + {l₂}) := by
      calc fullCycleType z' + ({k₂} + {l₂})
          = fullCycleType z' + {k₂, l₂} := rfl
        _ = ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + {k₂ + l₂} := hm2
        _ = ((k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂')) + ({k₂} + {l₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc2
  -- Unconditional transitivity of ⟨x', y'⟩:
  -- Every x0-cycle is contained in a single x'-cycle, and eu₁, eu₂ lie in the same x'-cycle!
  have htr' : Transitive x' y' z' := by
    let G := Subgroup.closure ({x', y', z'} : Set (Perm (Fin (d₁ + d₂))))
    have hx'_mem : x' ∈ G := Subgroup.subset_closure (by simp)
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hreach_x' : ∀ a b, x'.SameCycle a b → ∃ g ∈ G, g a = b := by
      rintro a b ⟨n, rfl⟩
      exact ⟨x' ^ n, Subgroup.zpow_mem G hx'_mem n, rfl⟩
    have hx0_to_x' : ∀ a b, x0.SameCycle a b → x'.SameCycle a b := by
      intro a b hab
      have hx0_to_xM : ∀ p q, x0.SameCycle p q → xM.SameCycle p q := by
        intro p q hpq
        by_cases h1 : x0.SameCycle eu₁ p
        · exact ((sameCycle_swap_mul x0 hx0_nu p).mpr (Or.inl h1)).symm.trans
            ((sameCycle_swap_mul x0 hx0_nu q).mpr (Or.inl (h1.trans hpq)))
        · by_cases h2 : x0.SameCycle eu₂ p
          · exact ((sameCycle_swap_mul x0 hx0_nu p).mpr (Or.inr h2)).symm.trans
              ((sameCycle_swap_mul x0 hx0_nu q).mpr (Or.inr (h2.trans hpq)))
          · exact (sameCycle_swap_mul_other x0 h1 h2).mpr hpq
      have hM : xM.SameCycle a b := hx0_to_xM a b hab
      by_cases h1 : xM.SameCycle ev₁ a
      · exact ((sameCycle_swap_mul xM hxM_nv a).mpr (Or.inl h1)).symm.trans
          ((sameCycle_swap_mul xM hxM_nv b).mpr (Or.inl (h1.trans hM)))
      · by_cases h2 : xM.SameCycle ev₂ a
        · exact ((sameCycle_swap_mul xM hxM_nv a).mpr (Or.inr h2)).symm.trans
            ((sameCycle_swap_mul xM hxM_nv b).mpr (Or.inr (h2.trans hM)))
        · exact (sameCycle_swap_mul_other xM h1 h2).mpr hM
    have hbridge : x'.SameCycle eu₁ eu₂ := by
      have hM : xM.SameCycle eu₁ eu₂ := (sameCycle_swap_mul x0 hx0_nu eu₂).mpr (Or.inr (SameCycle.refl _ _))
      have hne1 : ¬ xM.SameCycle ev₁ eu₁ := by
        intro h; have h1 := (sameCycle_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2).mp h
        exact hx0_nv1_u1 h1.symm
      have hne2 : ¬ xM.SameCycle ev₂ eu₁ := by
        intro h; have h1 := (sameCycle_swap_mul_other x0 hx0_nv2_u1 hx0_nv2_u2).mp h
        exact hx0_nv2_u1 h1.symm
      exact (sameCycle_swap_mul_other xM hne1 hne2).mpr hM
    -- Every inl a is G-connected to eu₁, and every inr b is G-connected to eu₂
    have hleft : ∀ a : Fin d₁, ∃ g ∈ G, g eu₁ = finSumFinEquiv (Sum.inl a) := by
      have hsub1 : ∀ g₁ ∈ Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))),
          ∀ a : Fin d₁, ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (g₁ a)) := by
        intro g₁ hg₁
        refine Subgroup.closure_induction (p := fun g₁ _ =>
            ∀ a : Fin d₁, ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (g₁ a)))
          ?_ ?_ ?_ ?_ hg₁
        · intro s hs a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with h | h
          · rw [h]
            exact hreach_x' _ _ (hx0_to_x' _ _ ((permSum_sameCycle_inl x₁ x₂ a (x₁ a)).mpr ⟨1, by simp⟩))
          · rw [h]
            exact ⟨y', hy'_mem, permSum_inl y₁ y₂ a⟩
        · intro a; exact ⟨1, Subgroup.one_mem G, rfl⟩
        · intro f₁ f₂ _ _ ih1 ih2 a
          rcases ih2 a with ⟨g2, hg2, h2⟩
          rcases ih1 (f₂ a) with ⟨g1, hg1, h1⟩
          exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
        · intro f₁ _ ih a
          rcases ih (f₁⁻¹ a) with ⟨g, hg, h1⟩
          refine ⟨g⁻¹, Subgroup.inv_mem G hg, ?_⟩
          rw [perm_apply_inv] at h1
          exact (g.symm_apply_eq).mpr h1.symm
      intro a
      rw [transitive_iff_xy hxyz₁] at htr₁
      rcases htr₁ u₁ a with ⟨g₁, hg₁, ha⟩
      rcases hsub1 g₁ hg₁ u₁ with ⟨g, hg, hga⟩
      exact ⟨g, hg, by rw [← ha]; exact hga⟩
    have hright : ∀ b : Fin d₂, ∃ g ∈ G, g eu₂ = finSumFinEquiv (Sum.inr b) := by
      have hsub2 : ∀ g₂ ∈ Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))),
          ∀ b : Fin d₂, ∃ g ∈ G, g (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (g₂ b)) := by
        intro g₂ hg₂
        refine Subgroup.closure_induction (p := fun g₂ _ =>
            ∀ b : Fin d₂, ∃ g ∈ G, g (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (g₂ b)))
          ?_ ?_ ?_ ?_ hg₂
        · intro s hs b
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with h | h
          · rw [h]
            exact hreach_x' _ _ (hx0_to_x' _ _ ((permSum_sameCycle_inr x₁ x₂ b (x₂ b)).mpr ⟨1, by simp⟩))
          · rw [h]
            exact ⟨y', hy'_mem, permSum_inr y₁ y₂ b⟩
        · intro b; exact ⟨1, Subgroup.one_mem G, rfl⟩
        · intro f₁ f₂ _ _ ih1 ih2 b
          rcases ih2 b with ⟨g2, hg2, h2⟩
          rcases ih1 (f₂ b) with ⟨g1, hg1, h1⟩
          exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
        · intro f₁ _ ih b
          rcases ih (f₁⁻¹ b) with ⟨g, hg, h1⟩
          refine ⟨g⁻¹, Subgroup.inv_mem G hg, ?_⟩
          rw [perm_apply_inv] at h1
          exact (g.symm_apply_eq).mpr h1.symm
      intro b
      rw [transitive_iff_xy hxyz₂] at htr₂
      rcases htr₂ u₂ b with ⟨g₂, hg₂, hb⟩
      rcases hsub2 g₂ hg₂ u₂ with ⟨g, hg, hgb⟩
      exact ⟨g, hg, by rw [← hb]; exact hgb⟩
    have hall : ∀ w : Fin (d₁ + d₂), ∃ g ∈ G, g eu₁ = w := by
      intro w
      rcases finSumFinEquiv.surjective w with ⟨s, rfl⟩
      rcases s with a | b
      · exact hleft a
      · rcases hreach_x' eu₁ eu₂ hbridge with ⟨gb, hgb, hbeq⟩
        rcases hright b with ⟨gr, hgr, hreq⟩
        exact ⟨gr * gb, Subgroup.mul_mem G hgr hgb, by simp [hbeq, hreq]⟩
    intro i j
    rcases hall i with ⟨gi, hgi, hi⟩
    rcases hall j with ⟨gj, hgj, hj⟩
    refine ⟨gj * gi⁻¹, Subgroup.mul_mem G hgj (Subgroup.inv_mem G hgi), ?_⟩
    have hgi_inv : gi⁻¹ i = eu₁ := (gi.symm_apply_eq).mpr hi.symm
    rw [Perm.mul_apply, hgi_inv, hj]
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-! ### Section 2: `HasTwoDarts` Builders and Unified `HasC2Leaves` (`C2_OK`) Engine -/

/-- In any transitive `(x, y, z)` where `x` has unique non-trivial cycle `p₁ ≥ 2`,
    every `z`-cycle contains a dart on the `p₁`-cycle of `x`. -/

private lemma exists_dart_oL_p1_on_z {d p₁ : ℕ} {x y z : Perm (Fin d)}
    (hp₁ : 2 ≤ p₁) (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p₁ ::ₘ Multiset.replicate (d - p₁) 1) (v₀ : Fin d) :
    ∃ e : Fin d, z.SameCycle v₀ e ∧ oL x e = p₁ := by
  by_contra hnone
  push Not at hnone
  have hfix : ∀ e : Fin d, z.SameCycle v₀ e → x e = e := by
    intro e he
    have hm : oL x e ∈ fullCycleType x := oL_mem_fullCycleType x e
    rw [hfx] at hm
    rcases Multiset.mem_cons.mp hm with heq | hrep
    · exact absurd heq (hnone e he)
    · exact (oL_eq_one_iff x e).mp (Multiset.eq_of_mem_replicate hrep)
  have hclosed : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
      ∀ e : Fin d, z.SameCycle v₀ e → z.SameCycle v₀ (g e) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => ∀ e, z.SameCycle v₀ e → z.SameCycle v₀ (g e))
      ?_ ?_ ?_ ?_ hg
    · intro s hs e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with h | h | h
      · rw [h, hfix e he]; exact he
      · rw [h]
        have hyz : y e = z⁻¹ e := by
          have h1 : x (y e) = z⁻¹ e := by
            have := congrArg (fun f : Perm (Fin d) => f e) (eq_inv_of_mul_eq_one_left hxyz)
            simpa [Perm.mul_apply] using this
          have hze : z.SameCycle v₀ (z⁻¹ e) := he.trans ⟨-1, rfl⟩
          have hfixz : x (z⁻¹ e) = z⁻¹ e := hfix _ hze
          exact x.injective (h1.trans hfixz.symm)
        rw [hyz]; exact he.trans ⟨-1, rfl⟩
      · rw [h]; exact he.trans ⟨1, by simp⟩
    · intro e he; exact he
    · intro g₁ g₂ _ _ ih1 ih2 e he; exact ih1 _ (ih2 e he)
    · intro g₁ _ ih e he
      -- finite set orbSet z v₀ is mapped into itself by g₁, hence bijectively
      have hinj : Function.Injective (fun a : orbSet z v₀ =>
          (⟨g₁ a.1, mem_orbSet.mpr (ih a.1 (mem_orbSet.mp a.2))⟩ : orbSet z v₀)) := by
        intro a b hab; exact Subtype.ext (g₁.injective (congrArg Subtype.val hab))
      have hsurj := Finite.injective_iff_surjective.mp hinj
      rcases hsurj ⟨e, mem_orbSet.mpr he⟩ with ⟨⟨a, ha⟩, hga⟩
      have hae : g₁ a = e := congrArg Subtype.val hga
      rw [show g₁⁻¹ e = a from (g₁.symm_apply_eq).mpr hae.symm]
      exact mem_orbSet.mp ha
  have hall : ∀ e : Fin d, x e = e := by
    intro e
    rcases htr v₀ e with ⟨g, hg, rfl⟩
    exact hfix _ (hclosed g hg v₀ (SameCycle.refl z v₀))
  have hp_mem : p₁ ∈ fullCycleType x := by rw [hfx]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hp_mem with ⟨u, hu⟩
  have h1 : oL x u = 1 := (oL_eq_one_iff x u).mpr (hall u)
  omega

/-- Build `HasTwoDarts` `(p₁, 1)` on `(K₁, K₂)` from `HasEdgeAt` on `Fin (d - 1)` via 1 `lift_opA`. -/
private lemma hasTwoDarts_r1_f_1 {d p₁ w K₁ K₂ : ℕ} {br cr : Multiset ℕ}
    (hp₁ : 2 ≤ p₁) (hpd : p₁ + 1 ≤ d) (hw : 2 ≤ w) (hK₂ : 2 ≤ K₂)
    (he : HasEdgeAt (d - 1) (p₁ ::ₘ Multiset.replicate (d - 1 - p₁) 1)
      ((w - 1) ::ₘ br) ((K₂ - 1) ::ₘ K₁ ::ₘ cr) (w - 1) (K₂ - 1)) :
    HasTwoDarts d (p₁ ::ₘ 1 ::ₘ Multiset.replicate (d - 1 - p₁) 1)
      (w ::ₘ br) (K₁ ::ₘ K₂ ::ₘ cr) p₁ 1 K₁ K₂ := by
  rcases he with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu]; exact hfz) with ⟨v₀, hnuv₀, hv₀⟩
  rcases exists_dart_oL_p1_on_z hp₁ hxyz htr hfx v₀ with ⟨e, hze, hxe⟩
  have hnue : ¬ z.SameCycle u e := fun h => hnuv₀ (h.trans hze.symm)
  have hoLze : oL z e = K₁ := by rw [← oL_of_sameCycle hze, hv₀]
  have heu : e ≠ u := fun h => hnue (h ▸ SameCycle.refl z u)
  rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, hz_other, hz_same⟩
  let t := swap u.succ (0 : Fin (d - 1 + 1))
  let x1 := t * ext0 x * t
  let y1 := t * ext0 y
  let z1 := ext0 z * t
  have hd_eq : d - 1 + 1 = d := by omega
  have hfx1' : fullCycleType x1 = p₁ ::ₘ 1 ::ₘ Multiset.replicate (d - 1 - p₁) 1 := by
    rw [hfx1, hfx]; simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = w ::ₘ br := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y1 + {w - 1} = (w ::ₘ br) + {w - 1} := by
      rw [hfy1, show w - 1 + 1 = w by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ cr := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {K₂ - 1} = (K₁ ::ₘ K₂ ::ₘ cr) + {K₂ - 1} := by
      rw [hfz1, show K₂ - 1 + 1 = K₂ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx1_u : oL x1 u.succ = 1 := (oL_eq_one_iff x1 u.succ).mpr (by
    simp only [x1, t, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right])
  have hx1_e : oL x1 e.succ = p₁ := by
    have hte : t e.succ = e.succ := swap_apply_of_ne_of_ne (fun h => heu (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
    have ht_inv : t⁻¹ = t := swap_inv _ _
    have ht_invol : ∀ y, t (t y) = y := fun y => by rw [← Perm.mul_apply]; simp [t]
    have hconj : x1 = t * ext0 x * t⁻¹ := by rw [ht_inv]
    have hsc_eq : ∀ a : Fin (d - 1 + 1), x1.SameCycle e.succ a ↔ (ext0 x).SameCycle e.succ (t a) := by
      intro a
      rw [hconj]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Perm.mul_apply, Perm.mul_apply, ht_inv, hte, ht_invol]
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Perm.mul_apply, Perm.mul_apply, ht_inv, hte, hn, ht_invol]
    have hcard : oL x1 e.succ = oL (ext0 x) e.succ := by
      unfold oL
      rw [← Finset.card_image_of_injective (orbSet x1 e.succ) t.injective]
      congr 1; ext a
      simp only [Finset.mem_image, mem_orbSet]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hsc_eq b).mp hb
      · intro ha; exact ⟨t a, (hsc_eq (t a)).mpr (by rw [ht_invol]; exact ha), ht_invol a⟩
    rw [hcard, ext0_oL_succ, hxe]
  have hnx1 : ¬ x1.SameCycle e.succ u.succ := fun h => by
    have := oL_of_sameCycle h; omega
  have hzu1 : oL z1 u.succ = K₂ := by
    have h1 : oL z1 u.succ = oL z u + 1 := (hz_same u (SameCycle.refl z u)).1
    rw [h1, hzu]; omega
  have hze1 : oL z1 e.succ = K₁ := by
    rw [(hz_other e hnue).1, hoLze]
  have hnz1 : ¬ z1.SameCycle e.succ u.succ := fun h => (hz_other e hnue).2 h.symm
  exact hasTwoDarts_cast hd_eq ⟨x1, y1, z1, e.succ, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1',
    hx1_e, hx1_u, hnx1, hze1, hzu1, hnz1⟩

/-- Build `HasTwoDarts` `(1, 1)` on `(K₁, K₂)` with `B = W₁ ::ₘ 1^u₁` from `HasR1` / `HasMultiTree`
    on `Fin (d - 2)` via two `lift_opA` applications. -/

private lemma hasTwoDarts_r1_1_1 {d W₁ K₁ K₂ : ℕ} {a_rem cr : Multiset ℕ}
    (hW₁ : 4 ≤ W₁) (hWd : W₁ ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hm : ∃ x y z : Perm (Fin (d - 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = a_rem ∧
      fullCycleType y = (W₁ - 2) ::ₘ Multiset.replicate (d - W₁) 1 ∧
      fullCycleType z = (K₁ - 1) ::ₘ (K₂ - 1) ::ₘ cr) :
    HasTwoDarts d (1 ::ₘ 1 ::ₘ a_rem) (W₁ ::ₘ Multiset.replicate (d - W₁) 1) (K₁ ::ₘ K₂ ::ₘ cr) 1 1 K₁ K₂ := by
  rcases hm with ⟨x0, y0, z0, hxyz0, htr0, hfx0, hfy0, hfz0⟩
  have hK1_mem : K₁ - 1 ∈ fullCycleType z0 := by rw [hfz0]; simp
  rcases exists_mem_oL_of_mem_fullCycleType hK1_mem with ⟨v₁0, hv₁0⟩
  have hinv0_xyz : y0⁻¹ * x0⁻¹ * z0⁻¹ = 1 := by
    calc y0⁻¹ * x0⁻¹ * z0⁻¹ = (z0 * (x0 * y0))⁻¹ := by group
      _ = (z0 * (x0 * y0 * z0) * z0⁻¹)⁻¹ := by group
      _ = 1 := by rw [hxyz0]; group
  have hinv0_tr : Transitive y0⁻¹ x0⁻¹ z0⁻¹ := by
    have hsub : Subgroup.closure ({x0, y0, z0} : Set (Perm (Fin (d - 2)))) ≤
        Subgroup.closure ({y0⁻¹, x0⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2)))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({y0⁻¹, g⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, x0⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({y0⁻¹, x0⁻¹, g⁻¹} : Set (Perm (Fin (d - 2))))))
    intro i j; rcases htr0 i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  have hfy0_inv : fullCycleType y0⁻¹ = (W₁ - 2) ::ₘ Multiset.replicate (d - 2 - (W₁ - 2)) 1 := by
    rw [fullCycleType_inv, hfy0, show d - 2 - (W₁ - 2) = d - W₁ by omega]
  rcases exists_dart_oL_p1_on_z (by omega : 2 ≤ W₁ - 2) hinv0_xyz hinv0_tr hfy0_inv v₁0 with
    ⟨u₁, hzu₁_inv, hyu₁_inv⟩
  have hzu₁_sc : z0.SameCycle v₁0 u₁ := (sameCycle_inv_iff z0 v₁0 u₁).mp hzu₁_inv
  have hyu₁ : oL y0 u₁ = W₁ - 2 := by rwa [oL_inv] at hyu₁_inv
  have hzu₁ : oL z0 u₁ = K₁ - 1 := by rw [← oL_of_sameCycle hzu₁_sc, hv₁0]
  rcases lift_opA hxyz0 htr0 u₁ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz1_same⟩
  let t₁ := swap u₁.succ (0 : Fin (d - 2 + 1))
  let x1 := t₁ * ext0 x0 * t₁
  let y1 := t₁ * ext0 y0
  let z1 := ext0 z0 * t₁
  have hfx1' : fullCycleType x1 = 1 ::ₘ a_rem := by
    rw [hfx1, hfx0]; simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = (W₁ - 1) ::ₘ Multiset.replicate (d - W₁) 1 := by
    rw [hyu₁, hfy0] at hfy1
    have h2 : fullCycleType y1 + {W₁ - 2} = ((W₁ - 1) ::ₘ Multiset.replicate (d - W₁) 1) + {W₁ - 2} := by
      rw [hfy1, show W₁ - 2 + 1 = W₁ - 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K₁ ::ₘ (K₂ - 1) ::ₘ cr := by
    rw [hzu₁, hfz0] at hfz1
    have h2 : fullCycleType z1 + {K₁ - 1} = (K₁ ::ₘ (K₂ - 1) ::ₘ cr) + {K₁ - 1} := by
      rw [hfz1, show K₁ - 1 + 1 = K₁ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx1_u1 : x1 u₁.succ = u₁.succ := by
    simp only [x1, t₁, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right]
  have hzu1_len : oL z1 u₁.succ = K₁ := by
    have h1 : oL z1 u₁.succ = oL z0 u₁ + 1 := (hz1_same u₁ (SameCycle.refl z0 u₁)).1
    rw [h1, hzu₁]; omega
  rcases exists_other_elem_of_fullCycleType z1 u₁.succ (by rw [hzu1_len]; exact hfz1') with
    ⟨v₂0, hnu1v20, hv₂0⟩
  have hinv1_xyz : y1⁻¹ * x1⁻¹ * z1⁻¹ = 1 := by
    calc y1⁻¹ * x1⁻¹ * z1⁻¹ = (z1 * (x1 * y1))⁻¹ := by group
      _ = (z1 * (x1 * y1 * z1) * z1⁻¹)⁻¹ := by group
      _ = 1 := by rw [hxyz1]; group
  have hinv1_tr : Transitive y1⁻¹ x1⁻¹ z1⁻¹ := by
    have hsub : Subgroup.closure ({x1, y1, z1} : Set (Perm (Fin (d - 2 + 1)))) ≤
        Subgroup.closure ({y1⁻¹, x1⁻¹, z1⁻¹} : Set (Perm (Fin (d - 2 + 1)))) := by
      rw [Subgroup.closure_le]; intro g hg
      have hgi : g⁻¹ ∈ ({y1⁻¹, x1⁻¹, z1⁻¹} : Set (Perm (Fin (d - 2 + 1)))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
        rcases hg with h | h | h <;> simp [h]
      simpa using Subgroup.inv_mem _ (Subgroup.subset_closure hgi)
    intro i j; rcases htr1 i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  have hfy1_inv : fullCycleType y1⁻¹ = (W₁ - 1) ::ₘ Multiset.replicate (d - 2 + 1 - (W₁ - 1)) 1 := by
    rw [fullCycleType_inv, hfy1', show d - 2 + 1 - (W₁ - 1) = d - W₁ by omega]
  rcases exists_dart_oL_p1_on_z (by omega : 2 ≤ W₁ - 1) hinv1_xyz hinv1_tr hfy1_inv v₂0 with
    ⟨u₂, hzu₂_inv, hyu₂_inv⟩
  have hzu₂_sc : z1.SameCycle v₂0 u₂ := (sameCycle_inv_iff z1 v₂0 u₂).mp hzu₂_inv
  have hyu₂ : oL y1 u₂ = W₁ - 1 := by rwa [oL_inv] at hyu₂_inv
  have hzu₂ : oL z1 u₂ = K₂ - 1 := by rw [← oL_of_sameCycle hzu₂_sc, hv₂0]
  have hnu12 : ¬ z1.SameCycle u₂ u₁.succ := fun h => hnu1v20 (h.symm.trans hzu₂_sc.symm)
  have hu12_ne : u₁.succ ≠ u₂ := fun h => hnu12 (h ▸ SameCycle.refl z1 u₂)
  -- Apply second lift_opA at u₂ -> u₁.succ.succ (oL x2 = 1, oL z2 = K₁) and u₂.succ (oL x2 = 1, oL z2 = K₂)
  rcases lift_opA hxyz1 htr1 u₂ with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, _, hz2_other, hz2_same⟩
  let t₂ := swap u₂.succ (0 : Fin (d - 2 + 1 + 1))
  let x2 := t₂ * ext0 x1 * t₂
  let y2 := t₂ * ext0 y1
  let z2 := ext0 z1 * t₂
  have hd_eq : d - 2 + 1 + 1 = d := by omega
  have hfx2' : fullCycleType x2 = 1 ::ₘ 1 ::ₘ a_rem := by
    rw [hfx2, hfx1']; simp only [← Multiset.singleton_add]; abel
  have hfy2' : fullCycleType y2 = W₁ ::ₘ Multiset.replicate (d - W₁) 1 := by
    rw [hyu₂, hfy1'] at hfy2
    have h2 : fullCycleType y2 + {W₁ - 1} = (W₁ ::ₘ Multiset.replicate (d - W₁) 1) + {W₁ - 1} := by
      rw [hfy2, show W₁ - 1 + 1 = W₁ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz2' : fullCycleType z2 = K₁ ::ₘ K₂ ::ₘ cr := by
    rw [hzu₂, hfz1'] at hfz2
    have h2 : fullCycleType z2 + {K₂ - 1} = (K₁ ::ₘ K₂ ::ₘ cr) + {K₂ - 1} := by
      rw [hfz2, show K₂ - 1 + 1 = K₂ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx2_u2 : x2 u₂.succ = u₂.succ := by
    simp only [x2, t₂, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right]
  have hx2_u1 : x2 u₁.succ.succ = u₁.succ.succ := by
    have hne : u₁.succ.succ ≠ u₂.succ := fun h => hu12_ne (Fin.succ_injective _ h)
    have ht1 : t₂ u₁.succ.succ = u₁.succ.succ := swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero _)
    simp only [x2, Perm.mul_apply, ht1, ext0_succ, hx1_u1]
  have hnx2 : ¬ x2.SameCycle u₁.succ.succ u₂.succ := fun h => by
    have h1 := h.eq_of_left hx2_u1
    exact hu12_ne (Fin.succ_injective _ h1)
  have hzu1_2 : oL z2 u₁.succ.succ = K₁ := by rw [(hz2_other u₁.succ hnu12).1, hzu1_len]
  have hzu2_2 : oL z2 u₂.succ = K₂ := by
    have h1 : oL z2 u₂.succ = oL z1 u₂ + 1 := (hz2_same u₂ (SameCycle.refl z1 u₂)).1
    rw [h1, hzu₂]; omega
  have hnz2 : ¬ z2.SameCycle u₁.succ.succ u₂.succ := fun h => (hz2_other u₁.succ hnu12).2 h.symm
  exact hasTwoDarts_cast hd_eq ⟨x2, y2, z2, u₁.succ.succ, u₂.succ, hxyz2, htr2, hfx2', hfy2', hfz2',
    (oL_eq_one_iff x2 _).mpr hx2_u1, (oL_eq_one_iff x2 _).mpr hx2_u2, hnx2, hzu1_2, hzu2_2, hnz2⟩

private lemma multiset_card_erase_eq {α : Type*} [DecidableEq α] {s : Multiset α} {a : α}
    (h : a ∈ s) : (s.erase a).card = s.card - 1 := by
  rw [Multiset.card_erase_of_mem h, Nat.pred_eq_sub_one]

private lemma multiset_count_erase {α : Type*} [DecidableEq α] (a b : α) (s : Multiset α) :
    (s.erase a).count b = if b = a then s.count a - 1 else s.count b := by
  split_ifs with h
  · subst h; exact Multiset.count_erase_self _ _
  · exact Multiset.count_erase_of_ne h s

private lemma multiset_add_sub_cancel_of_le {α : Type*} [DecidableEq α] {s t : Multiset α}
    (h : s ≤ t) : s + (t - s) = t := by
  rw [add_comm]; exact tsub_add_cancel_of_le h

private lemma multiset_sum_le_card_of_le_one {M : Multiset ℕ} (h : ∀ x ∈ M, x ≤ 1) :
    M.sum ≤ M.card := by
  have h1 := list_sum_le_length_mul (L := M.toList) (a := 1) (fun x hx => h x (Multiset.mem_toList.mp hx))
  rw [← Multiset.sum_coe, Multiset.coe_toList, Multiset.length_toList, mul_one] at h1
  exact h1

/-! ### Section 1: Single-Fixed-Point Multi-Tree Builders (`HasOneFixedOn`) -/

/-- A genus-0 multi-tree `(x, y, z)` on `Fin d` with `x = {f, 1^{d-f}}` possessing a dart `u`
    fixed by `x` (`oL x u = 1`) and lying on a `K`-cycle of `z` (`oL z u = K`). -/
private def HasOneFixedOn (d f : ℕ) (B C : Multiset ℕ) (K : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = B ∧ fullCycleType z = C ∧
    oL x u = 1 ∧ oL z u = K

private lemma hasOneFixedOn_cast {d d' f f' : ℕ} (hd : d = d') (hf : f = f')
    {B C : Multiset ℕ} {K : ℕ} (h : HasOneFixedOn d f B C K) :
    HasOneFixedOn d' f' B C K := by
  subst hd; subst hf; exact h

/-- Lift a `HasMultiTreeEdgeAt` on `Fin (d - 1)` via one `lift_opA` to get `HasOneFixedOn`. -/
private lemma hasOneFixedOn_of_edgeAt {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hw : 2 ≤ w) (hK : 2 ≤ K) (hf_eq : B'.card + C'.card + 1 = f) (hfd : f + 1 ≤ d)
    (he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1)) :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  rcases he with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hc : ((w - 1) ::ₘ B').card + ((K - 1) ::ₘ C').card - 1 = f := by
    simp only [Multiset.card_cons]; omega
  rw [hc] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d - 1 + 1))
  let x1 := t * ext0 x * t
  let y1 := t * ext0 y
  let z1 := ext0 z * t
  have hfx1' : fullCycleType x1 = f ::ₘ Multiset.replicate (d - 1 + 1 - f) 1 := by
    rw [hfx1, hfx]
    have hrep : d - 1 + 1 - f = (d - 1 - f) + 1 := by omega
    rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = w ::ₘ B' := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y1 + {w - 1} = (w ::ₘ B') + {w - 1} := by
      rw [hfy1, show w - 1 + 1 = w by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K ::ₘ C' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {K - 1} = (K ::ₘ C') + {K - 1} := by
      rw [hfz1, show K - 1 + 1 = K by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hxu1 : oL x1 u.succ = 1 := (oL_eq_one_iff x1 u.succ).mpr (by
    simp only [x1, t, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right])
  have hzu1 : oL z1 u.succ = K := by
    have h1 := (hz_same u (SameCycle.refl z u)).1
    rw [hzu] at h1; dsimp only [z1, t]; omega
  have hd_eq : d - 1 + 1 = d := by omega
  exact hasOneFixedOn_cast hd_eq rfl ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hzu1⟩

/-- Helper: for any non-empty positive multiset `M`, `M.gcd * M.card ≤ M.sum`. -/
private lemma multiset_gcd_mul_card_le_sum (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) :
    M.gcd * M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_pos : 0 < a := hpos a (Multiset.mem_cons_self _ _)
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hga : (a ::ₘ s).gcd ≤ a := Nat.le_of_dvd ha_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
    have h1 : (a ::ₘ s).gcd * s.card ≤ s.gcd * s.card := by
      by_cases hs0 : s = 0
      · subst hs0; simp
      · rcases Multiset.exists_mem_of_ne_zero hs0 with ⟨b, hb⟩
        have hg_pos : 0 < s.gcd := by
          by_contra h0
          have hg0 : s.gcd = 0 := by omega
          have := Multiset.gcd_dvd hb
          rw [hg0, zero_dvd_iff] at this
          have := hs_pos b hb; omega
        have hgs : (a ::ₘ s).gcd ≤ s.gcd := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_cons_of_mem hx))
        exact Nat.mul_le_mul_right _ hgs
    have h2 := ih hs_pos
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.mul_succ]
    omega

/-- Explicit `Fin d` star map (`x = 1`, `y = finRotate d`, `z = (finRotate d)⁻¹`). -/
private lemma hasOneFixedOn_star_singleton {d : ℕ} (hd : 2 ≤ d) :
    HasOneFixedOn d 1 {d} {d} d := by
  have : NeZero d := ⟨by omega⟩
  let e0 : Fin d := ⟨0, by omega⟩
  let y : Perm (Fin d) := finRotate d
  let z : Perm (Fin d) := y⁻¹
  have hy_pow : ∀ k : ℕ, (y ^ k) e0 = ⟨k % d, Nat.mod_lt k (by omega)⟩ := by
    intro k
    induction k with
    | zero => exact Fin.ext (by simp [e0])
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      change finRotate d ⟨k % d, Nat.mod_lt k (by omega)⟩ = ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩
      have h1val : (1 : Fin d).val = 1 := by
        rw [Fin.val_one' d, Nat.mod_eq_of_lt (by omega : 1 < d)]
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add, h1val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hy_sc : ∀ i : Fin d, y.SameCycle e0 i := fun i =>
    ⟨(i.val : ℤ), by rw [zpow_natCast, hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  have htr : Transitive (1 : Perm (Fin d)) y z := by
    intro i j
    have hy_mem : y ∈ Subgroup.closure ({(1 : Perm (Fin d)), y, z} : Set (Perm (Fin d))) :=
      Subgroup.subset_closure (by simp)
    have hgi : (y ^ i.val) e0 = i := by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hgj : (y ^ j.val) e0 = j := by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    refine ⟨y ^ j.val * (y ^ i.val)⁻¹,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hy_mem _) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hy_mem _)), ?_⟩
    have hinv : (y ^ i.val)⁻¹ i = e0 := by
      calc (y ^ i.val)⁻¹ i = (y ^ i.val)⁻¹ ((y ^ i.val) e0) := congrArg _ hgi.symm
        _ = e0 := perm_inv_apply _ e0
    rw [Perm.mul_apply, hinv, hgj]
  have hy_oL : oL y e0 = d := by
    have horb : orbSet y e0 = Finset.univ := by ext i; simp [mem_orbSet, hy_sc i]
    rw [oL, horb, Finset.card_univ, Fintype.card_fin]
  have hfy : fullCycleType y = {d} := by
    have hne : y e0 ≠ e0 := by
      have h1 := hy_pow 1; rw [pow_one] at h1; rw [h1]
      intro h; have := congrArg Fin.val h; dsimp [e0] at this
      rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at this; omega
    have hcyc : y.IsCycle := ⟨e0, hne, fun i _ => hy_sc i⟩
    have hct : y.cycleType = {d} := by
      rw [hcyc.cycleType]
      have hsup : y.support = orbSet y e0 := by
        rw [orbSet_eq_support_cycleOf hne, hcyc.cycleOf_eq hne]
      rw [hsup]; exact congrArg (fun n => ({n} : Multiset ℕ)) hy_oL
    rw [fullCycleType, hct, Multiset.sum_singleton, Nat.sub_self, Multiset.replicate_zero, add_zero]
  have hfx : fullCycleType (1 : Perm (Fin d)) = 1 ::ₘ Multiset.replicate (d - 1) 1 := by
    rw [fullCycleType, cycleType_one, Multiset.sum_zero, Nat.sub_zero, zero_add]
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
  refine ⟨1, y, z, e0, by simp [z], htr, hfx, hfy, by rw [show z = y⁻¹ from rfl, fullCycleType_inv, hfy],
    (oL_eq_one_iff 1 e0).mpr rfl, by rw [show z = y⁻¹ from rfl, oL_inv, hy_oL]⟩

/-- Unconditional single-fixed-point star on `C = {d}` (`sum(B) = d`, `B.card + 1 ≤ d`, `2 ≤ d`). -/
private lemma hasOneFixedOn_of_star_C {d : ℕ} {B : Multiset ℕ}
    (hd : 2 ≤ d) (hBpos : ∀ x ∈ B, 0 < x) (hBsum : B.sum = d) (hBcard : B.card + 1 ≤ d) :
    HasOneFixedOn d B.card B {d} d := by
  by_cases h1 : B.card = 1
  · rcases Multiset.card_eq_one.mp h1 with ⟨w, rfl⟩
    rw [Multiset.sum_singleton] at hBsum; subst hBsum
    simpa using hasOneFixedOn_star_singleton hd
  · have hcard2 : 2 ≤ B.card := by
      have hne : B ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hBsum; omega
      have := Multiset.card_pos.mpr hne; omega
    have hex2 : ∃ w ∈ B, 2 ≤ w := by
      by_contra hall
      push Not at hall
      have hle : B.sum ≤ B.card :=
        multiset_sum_le_card_of_le_one (fun x hx => by have := hall x hx; omega)
      omega
    rcases hex2 with ⟨w, hwB, hw2⟩
    let B' := B.erase w
    have hBeq : w ::ₘ B' = B := Multiset.cons_erase hwB
    have hB'card : B'.card = B.card - 1 := multiset_card_erase_eq hwB
    have hB'sum : (w - 1) + B'.sum = d - 1 := by
      have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; omega
    have hpos0 : ∀ x ∈ ((w - 1) ::ₘ B'), 0 < x := by
      intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hBpos x (Multiset.mem_of_mem_erase hxb)
    have hgcd_le : (((w - 1) ::ₘ B') + {d - 1}).gcd * (((w - 1) ::ₘ B').card + ({d - 1} : Multiset ℕ).card - 1) ≤ d - 1 := by
      have hc : ((w - 1) ::ₘ B').card + ({d - 1} : Multiset ℕ).card - 1 = ((w - 1) ::ₘ B').card := by simp
      rw [hc]
      have hg : (((w - 1) ::ₘ B') + {d - 1}).gcd ≤ ((w - 1) ::ₘ B').gcd := by
        have hgpos : 0 < ((w - 1) ::ₘ B').gcd := by
          by_contra h0
          have hg0 : ((w - 1) ::ₘ B').gcd = 0 := by omega
          have := Multiset.gcd_dvd (Multiset.mem_cons_self (w - 1) B')
          rw [hg0, zero_dvd_iff] at this; omega
        exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
      calc (((w - 1) ::ₘ B') + {d - 1}).gcd * ((w - 1) ::ₘ B').card
          ≤ ((w - 1) ::ₘ B').gcd * ((w - 1) ::ₘ B').card := Nat.mul_le_mul_right _ hg
        _ ≤ ((w - 1) ::ₘ B').sum := multiset_gcd_mul_card_le_sum _ hpos0
        _ = d - 1 := by rw [Multiset.sum_cons]; exact hB'sum
    have hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ B') {d - 1} :=
      universal_multiTree (((w - 1) ::ₘ B').card + 1)
        (by simp) Multiset.cons_ne_zero (Multiset.singleton_ne_zero _)
        hpos0 (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega)
        (by rw [Multiset.sum_cons]; exact hB'sum) (Multiset.sum_singleton _) hgcd_le
    rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self (w - 1) B') with ⟨u, hyu⟩
    have hzu : oL z u = d - 1 := oL_eq_of_fullCycleType_singleton hfz u
    have he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((d - 1) ::ₘ 0) (w - 1) (d - 1) :=
      ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hres := hasOneFixedOn_of_edgeAt (d := d) (f := B.card) (w := w) (K := d) (B' := B') (C' := 0)
      hw2 hd (by simp [hB'card]; omega) hBcard he
    rw [hBeq] at hres
    simpa using hres

/-- Unconditional single-fixed-point star on `B = {d}` (`K + C'.sum = d`, `C'.card + 2 ≤ d`, `2 ≤ K`). -/
private lemma hasOneFixedOn_of_star_B {d K : ℕ} {C' : Multiset ℕ}
    (hK : 2 ≤ K) (hCpos : ∀ x ∈ C', 0 < x) (hCsum : K + C'.sum = d) (hCcard : C'.card + 2 ≤ d) :
    HasOneFixedOn d (C'.card + 1) {d} (K ::ₘ C') K := by
  have hd : 2 ≤ d := by omega
  have hpos0 : ∀ x ∈ ((K - 1) ::ₘ C'), 0 < x := by
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxc
    · omega
    · exact hCpos x hxc
  have hgcd_le : ({d - 1} + ((K - 1) ::ₘ C')).gcd * (({d - 1} : Multiset ℕ).card + ((K - 1) ::ₘ C').card - 1) ≤ d - 1 := by
    have hc : ({d - 1} : Multiset ℕ).card + ((K - 1) ::ₘ C').card - 1 = ((K - 1) ::ₘ C').card := by simp
    rw [hc]
    have hg : ({d - 1} + ((K - 1) ::ₘ C')).gcd ≤ ((K - 1) ::ₘ C').gcd := by
      have hgpos : 0 < ((K - 1) ::ₘ C').gcd := by
        by_contra h0
        have hg0 : ((K - 1) ::ₘ C').gcd = 0 := by omega
        have := Multiset.gcd_dvd (Multiset.mem_cons_self (K - 1) C')
        rw [hg0, zero_dvd_iff] at this; omega
      exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
    calc ({d - 1} + ((K - 1) ::ₘ C')).gcd * ((K - 1) ::ₘ C').card
        ≤ ((K - 1) ::ₘ C').gcd * ((K - 1) ::ₘ C').card := Nat.mul_le_mul_right _ hg
      _ ≤ ((K - 1) ::ₘ C').sum := multiset_gcd_mul_card_le_sum _ hpos0
      _ = d - 1 := by rw [Multiset.sum_cons]; omega
  have hmt : HasMultiTree (d - 1) {d - 1} ((K - 1) ::ₘ C') :=
    universal_multiTree (1 + ((K - 1) ::ₘ C').card)
      (by simp) (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
      (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega) hpos0
      (Multiset.sum_singleton _) (by rw [Multiset.sum_cons]; omega) hgcd_le
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self (K - 1) C') with ⟨u, hzu⟩
  have hyu : oL y u = d - 1 := oL_eq_of_fullCycleType_singleton hfy u
  have he : HasMultiTreeEdgeAt (d - 1) ((d - 1) ::ₘ 0) ((K - 1) ::ₘ C') (d - 1) (K - 1) :=
    ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have := hasOneFixedOn_of_edgeAt (d := d) (f := C'.card + 1) (w := d) (K := K) (B' := 0) (C' := C')
    hd hK (by simp) hCcard he
  simpa using this

/-- Leaf-guarded single-fixed-point multi-tree builder (`3 ≤ f`, `1 ∈ B' ∨ 1 ∈ C'`). -/
private lemma hasOneFixedOn_of_leaf {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hf3 : 3 ≤ f) (hfd : f + 1 ≤ d) (hw : 2 ≤ w) (hK : 2 ≤ K) (hwK : 5 ≤ w + K)
    (hBpos : ∀ x ∈ B', 0 < x) (hCpos : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card + 1 = f) (hBsum : w + B'.sum = d) (hCsum : K + C'.sum = d)
    (hleaf : 1 ∈ B' ∨ 1 ∈ C') :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  have he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1) :=
    universal_multiTree_edgeAt (d - 1) (by omega) (by omega) (by omega) (by omega)
      hBpos hCpos (by omega) (by omega) (by omega) hleaf
  exact hasOneFixedOn_of_edgeAt hw hK hcard hfd he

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

/-- Leaf-free `HasOneFixedOn` via `multiTree_to_edge_1v` + `(w - 2)` steps of `lift_opA` + final `lift_opA`
    when `2 ≤ w < K`, `w - 1 ≤ d - f`, and `gcd = 1` on `(B', (K - w) ::ₘ C')`. -/
private lemma hasOneFixedOn_of_iter_opA_1v {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hw2 : 2 ≤ w) (hwK : w < K) (hwK5 : 5 ≤ w + K) (hcard : B'.card + C'.card + 1 = f)
    (hs : w ≤ d - f + 1) (hB'ne : B' ≠ 0)
    (hBpos : ∀ x ∈ B', 0 < x) (hCpos : ∀ y ∈ C', 0 < y)
    (hBsum : w + B'.sum = d) (hCsum : K + C'.sum = d)
    (hgcd : (B' + ((K - w) ::ₘ C')).gcd * (f - 1) ≤ d - w) :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  have hf_sub : B'.card + ((K - w) ::ₘ C').card - 1 = f - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - w) B' ((K - w) ::ₘ C') :=
    universal_multiTree (B'.card + ((K - w) ::ₘ C').card) rfl hB'ne Multiset.cons_ne_zero
      hBpos (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxc; omega; exact hCpos x hxc)
      (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [hf_sub]; exact hgcd)
  have he0 : HasMultiTreeEdgeAt (d - w + 1) (1 ::ₘ B') ((K - w + 1) ::ₘ C') 1 (K - w + 1) :=
    multiTree_to_edge_1v (by omega) (by omega) (by omega) (by
      have h1 : d - w + 1 - 1 = d - w := by omega
      have h2 : K - w + 1 - 1 = K - w := by omega
      rw [h1, h2]; exact hmt)
  have he1 := hasMultiTreeEdgeAt_iter_opA (w - 2) (by omega) (by omega) (by omega) he0
  have he2 : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1) := by
    have hd1 : d - w + 1 + (w - 2) = d - 1 := by omega
    have hw1 : 1 + (w - 2) = w - 1 := by omega
    have hv1 : K - w + 1 + (w - 2) = K - 1 := by omega
    rw [hw1, hv1] at he1
    exact edgeAt_cast hd1 he1
  exact hasOneFixedOn_of_edgeAt hw2 (by omega) hcard (by omega) he2

/-! ### Section 2: Gluing Two `HasOneFixedOn` Trees into `HasTwoDarts (1, 1)` and `lift_opW`/`lift_opB` -/

/-- Helper: find a gluing dart `e` on the `w`-cycle of `y` with `oL x (y e) = f` and
    `¬ x.SameCycle (y e) u` in a `HasOneFixedOn` constellation (`1 ≤ f`, `f + 1 ≤ d`). -/
private lemma hasOneFixedOn_glue_dart {d f w : ℕ} {B' : Multiset ℕ}
    {x y z : Perm (Fin d)} {u : Fin d}
    (hf1 : 1 ≤ f) (hfd : f + 1 ≤ d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hfy : fullCycleType y = w ::ₘ B')
    (hxu : oL x u = 1) :
    ∃ e : Fin d, oL y e = w ∧ oL x (y e) = f ∧ ¬ x.SameCycle (y e) u := by
  by_cases hf2 : 2 ≤ f
  · rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w B') with ⟨e₀, he₀⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg e₀ with ⟨e, hysc, hxsc⟩
    have hoy : oL y e = w := by rw [← oL_of_sameCycle hysc, he₀]
    have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hxsc, hg]
    exact ⟨e, hoy, hox, fun h => by have := oL_of_sameCycle h; omega⟩
  · have hf_eq : f = 1 := by omega
    have hx1 : x = 1 := Equiv.ext fun v => by
      have hm := oL_mem_fullCycleType x v
      rw [hfx, hf_eq] at hm
      have hv1 : oL x v = 1 := by
        rcases Multiset.mem_cons.mp hm with h | h
        · exact h
        · exact Multiset.eq_of_mem_replicate h
      exact (oL_eq_one_iff x v).mp hv1
    have hcard_y1 : (fullCycleType y).card = 1 := by
      have hne : w ::ₘ B' ≠ 0 := Multiset.cons_ne_zero
      by_contra hne1
      have hge2 : 2 ≤ (fullCycleType y).card := by
        have := Multiset.card_pos.mpr (hfy ▸ hne); omega
      have hzy : z = y⁻¹ := by rw [hx1, one_mul] at hxyz; exact eq_inv_of_mul_eq_one_right hxyz
      have hall_y : ∀ a b : Fin d, y.SameCycle a b := by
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
        | inv f _ ih => have h := (ih (f⁻¹ a)).symm; rw [perm_apply_inv] at h; exact h
      have horb : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (hall_y u v))
      have hoLd : oL y u = d := by simp [oL, horb]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rwa [hoLd] at h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra h0
        rcases Multiset.exists_mem_of_ne_zero h0 with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      rw [hrest, hrest0] at hge2; simp at hge2
    have hB'0 : B' = 0 := by
      have := hcard_y1; rw [hfy, Multiset.card_cons] at this
      exact Multiset.card_eq_zero.mp (by omega)
    have hwd : w = d := by
      have := fullCycleType_sum_eq y; simp [hfy, hB'0] at this; exact this
    obtain ⟨v, _, hvu⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin d)).card by simp; omega) u
    refine ⟨y⁻¹ v, ?_, ?_, ?_⟩
    · have hfys : fullCycleType y = {d} := by rw [hfy, hB'0, hwd]; rfl
      exact (oL_eq_of_fullCycleType_singleton hfys (y⁻¹ v)).trans hwd.symm
    · rw [perm_apply_inv, hf_eq, hx1]; exact (oL_eq_one_iff 1 v).mpr rfl
    · rw [perm_apply_inv, hx1]; intro hsc; exact hvu (hsc.eq_of_left rfl)

/-- 1-vertex gluing of two `HasOneFixedOn` multi-trees into `HasTwoDarts (1, 1)` on `(K₁, K₂)`. -/
private lemma glue_two_oneFixed {d₁ d₂ f₁ f₂ w₁ w₂ K₁ K₂ : ℕ} {B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hf₁ : 1 ≤ f₁) (hf₁d : f₁ + 1 ≤ d₁) (hf₂ : 1 ≤ f₂) (hf₂d : f₂ + 1 ≤ d₂)
    (h1 : HasOneFixedOn d₁ f₁ (w₁ ::ₘ B₁') (K₁ ::ₘ C₁') K₁)
    (h2 : HasOneFixedOn d₂ f₂ (w₂ ::ₘ B₂') (K₂ ::ₘ C₂') K₂) :
    HasTwoDarts (d₁ + d₂)
      ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1)
      ((w₁ + w₂) ::ₘ (B₁' + B₂'))
      (K₁ ::ₘ K₂ ::ₘ (C₁' + C₂')) 1 1 K₁ K₂ := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hxu₁, hzu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hxu₂, hzu₂⟩
  rcases hasOneFixedOn_glue_dart hf₁ hf₁d hxyz₁ htr₁ hfx₁ hfy₁ hxu₁ with ⟨e₁, hye₁, hxe₁, hnxe₁⟩
  rcases hasOneFixedOn_glue_dart hf₂ hf₂d hxyz₂ htr₂ hfx₂ hfy₂ hxu₂ with ⟨e₂, hye₂, hxe₂, hnxe₂⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl e₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr e₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ e₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ e₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ e₁ e₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ e₁ e₂
  have hnx : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ e₁) (y₂ e₂)
  have hny : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ e₁ e₂
  have hfx' : fullCycleType x' =
      (f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1 := by
    have hm := fullCycleType_mul_swap (permSum x₁ x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxe₁, hxe₂] at hm
    have hrep : (d₁ - f₁) + (d₂ - f₂) = (d₁ + d₂ - (f₁ + f₂) - 2) + 2 := by omega
    have hcancel : fullCycleType x' + ({f₁} + {f₂}) =
        ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1) + ({f₁} + {f₂}) := by
      calc fullCycleType x' + ({f₁} + {f₂})
          = fullCycleType x' + {f₁, f₂} := rfl
        _ = (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) + {f₁ + f₂} := hm
        _ = ((f₁ + f₂) ::ₘ (Multiset.replicate (d₁ - f₁) 1 + Multiset.replicate (d₂ - f₂) 1)) + ({f₁} + {f₂}) := by
            simp only [← Multiset.singleton_add]; abel
        _ = ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1) + ({f₁} + {f₂}) := by
            rw [← Multiset.replicate_add, hrep, Multiset.replicate_add]
            have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
            rw [h2r]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (B₁' + B₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hye₁, hye₂] at hm
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (B₁' + B₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ B₁') + (w₂ ::ₘ B₂') + {w₁ + w₂} := hm
        _ = ((w₁ + w₂) ::ₘ (B₁' + B₂')) + ({w₁} + {w₂}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = K₁ ::ₘ K₂ ::ₘ (C₁' + C₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  let eu₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let eu₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  have hnu1_j1 : ¬ (permSum x₁ x₂).SameCycle j₁ eu₁ := fun h =>
    hnxe₁ ((permSum_sameCycle_inl x₁ x₂ (y₁ e₁) u₁).mp h)
  have hnu1_j2 : ¬ (permSum x₁ x₂).SameCycle j₂ eu₁ := fun h =>
    permSum_not_sameCycle_lr x₁ x₂ u₁ (y₂ e₂) h.symm
  have hnu2_j1 : ¬ (permSum x₁ x₂).SameCycle j₁ eu₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ e₁) u₂
  have hnu2_j2 : ¬ (permSum x₁ x₂).SameCycle j₂ eu₂ := fun h =>
    hnxe₂ ((permSum_sameCycle_inr x₁ x₂ (y₂ e₂) u₂).mp h)
  have hxu1' : oL x' eu₁ = 1 := by
    rw [oL_mul_swap_other (permSum x₁ x₂) hnu1_j1 hnu1_j2, permSum_oL_inl, hxu₁]
  have hxu2' : oL x' eu₂ = 1 := by
    rw [oL_mul_swap_other (permSum x₁ x₂) hnu2_j1 hnu2_j2, permSum_oL_inr, hxu₂]
  have hnxu : ¬ x'.SameCycle eu₁ eu₂ := by
    rw [sameCycle_mul_swap_other (permSum x₁ x₂) hnu1_j1 hnu1_j2]
    exact permSum_not_sameCycle_lr x₁ x₂ u₁ u₂
  have hzu1' : oL z' eu₁ = K₁ := by rw [permSum_oL_inl, hzu₁]
  have hzu2' : oL z' eu₂ = K₂ := by rw [permSum_oL_inr, hzu₂]
  have hnzu : ¬ z'.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  exact ⟨x', y', z', eu₁, eu₂, hxyz', htr', hfx', hfy', hfz', hxu1', hxu2', hnxu, hzu1', hzu2', hnzu⟩

/-- Find a dart on a third cycle `k` of `p` disjoint from two distinct cycles `u, v`. -/
private lemma exists_third_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u v : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (_huv : ¬ p.SameCycle u v)
    (h : fullCycleType p = oL p u ::ₘ oL p v ::ₘ k ::ₘ rest) :
    ∃ w : Fin m, ¬ p.SameCycle u w ∧ ¬ p.SameCycle v w ∧ oL p w = k := by
  classical
  have hk_pos : 0 < k := fullCycleType_pos p k (by rw [h]; simp)
  let S := Finset.univ.filter (fun w : Fin m => oL p w = k)
  let U : Finset (Fin m) := if oL p u = k then orbSet p u else ∅
  let V : Finset (Fin m) := if oL p v = k then orbSet p v else ∅
  have hS_card : S.card = k * (fullCycleType p).count k := (mul_count_fullCycleType p k).symm
  have hcnt : (if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1 ≤ (fullCycleType p).count k := by
    rw [h]
    simp only [Multiset.count_cons]
    split_ifs <;> omega
  have hU_card : U.card = (if oL p u = k then 1 else 0) * k := by
    dsimp [U]; split_ifs with h1
    · rw [one_mul]; exact h1
    · simp
  have hV_card : V.card = (if oL p v = k then 1 else 0) * k := by
    dsimp [V]; split_ifs with h1
    · rw [one_mul]; exact h1
    · simp
  have hUV_le : (U ∪ V).card ≤ U.card + V.card := Finset.card_union_le U V
  have hlt : (U ∪ V).card < S.card := by
    rw [hS_card]
    have hmul : ((if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1) * k ≤
        (fullCycleType p).count k * k := Nat.mul_le_mul_right k hcnt
    rw [Nat.mul_comm k]
    have hexp : ((if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1) * k =
        U.card + V.card + k := by
      rw [hU_card, hV_card]; ring
    omega
  obtain ⟨w, hwS, hwUV⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwk : oL p w = k := (Finset.mem_filter.mp hwS).2
  have hnuw : ¬ p.SameCycle u w := by
    intro hsc
    have hou : oL p u = k := (oL_of_sameCycle hsc).trans hwk
    apply hwUV
    exact Finset.mem_union_left V (by simp [U, hou, mem_orbSet, hsc])
  have hnvw : ¬ p.SameCycle v w := by
    intro hsc
    have hov : oL p v = k := (oL_of_sameCycle hsc).trans hwk
    apply hwUV
    exact Finset.mem_union_right U (by simp [V, hov, mem_orbSet, hsc])
  exact ⟨w, hnuw, hnvw, hwk⟩

/-- `lift_opW` preserves `HasTwoDarts (1, 1)` on `(K₁, K₂)` while adding `1` to `C`, `f → f+1`, `b → b+1`. -/
private lemma hasTwoDarts_11_lift_opW {d f b K₁ K₂ : ℕ} {B' C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (_hfd : f + 2 ≤ d)
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (b ::ₘ B') (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts (d + 1) ((f + 1) ::ₘ Multiset.replicate (d - f) 1)
      ((b + 1) ::ₘ B') (K₁ ::ₘ K₂ ::ₘ 1 ::ₘ C') 1 1 K₁ K₂ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self b B') with ⟨e₀, he₀⟩
  rcases exists_face_dart_y_gen hxyz htr (by omega) hfx hg e₀ with ⟨e, hysc, hxsc⟩
  have hoy : oL y e = b := by rw [← oL_of_sameCycle hysc, he₀]
  have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hxsc, hg]
  rcases lift_opW hxyz htr e with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _, hz_pres⟩
  let sw := swap e.succ (0 : Fin (d + 1))
  let ty := swap (y e).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty
  let y1 := ext0 y * sw
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hox, hfx] at hfx1
    have hc : fullCycleType x1 + {f} = ((f + 1) ::ₘ Multiset.replicate (d - f) 1) + {f} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1' : fullCycleType y1 = (b + 1) ::ₘ B' := by
    rw [hoy, hfy] at hfy1
    have hc : fullCycleType y1 + {b} = ((b + 1) ::ₘ B') + {b} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ 1 ::ₘ C' := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hnu_ye : ¬ (ext0 x).SameCycle (y e).succ u.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) u).mp h); omega
  have hnu_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero x u h.symm
  have hnv_ye : ¬ (ext0 x).SameCycle (y e).succ v.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) v).mp h); omega
  have hnv_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) v.succ := fun h => ext0_not_sameCycle_zero x v h.symm
  have hxu1 : oL x1 u.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_oL_succ, hxu]
  have hxv1 : oL x1 v.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnv_ye hnv_0, ext0_oL_succ, hxv]
  have hnx1 : ¬ x1.SameCycle u.succ v.succ := by
    rw [sameCycle_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_sameCycle_succ]; exact hnx
  have hzu1 : oL z1 u.succ = K₁ := by rw [(hz_pres u).1, hzu]
  have hzv1 : oL z1 v.succ = K₂ := by rw [(hz_pres v).1, hzv]
  have hnz1 : ¬ z1.SameCycle u.succ v.succ := by rw [(hz_pres u).2 v]; exact hnz
  exact ⟨x1, y1, z1, u.succ, v.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hxv1, hnx1, hzu1, hzv1, hnz1⟩

/-- `lift_opB` preserves `HasTwoDarts (1, 1)` on `(K₁, K₂)` while adding `1` to `B`, `f → f+1`, `z₀ → z₀+1`. -/
private lemma hasTwoDarts_11_lift_opB {d f z₀ K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (_hfd : f + 2 ≤ d)
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ z₀ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts (d + 1) ((f + 1) ::ₘ Multiset.replicate (d - f) 1)
      (1 ::ₘ B) (K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C') 1 1 K₁ K₂ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  have hfz_eq : fullCycleType z = oL z u ::ₘ oL z v ::ₘ z₀ ::ₘ C' := by rw [hzu, hzv, hfz]
  rcases exists_third_elem_of_fullCycleType z u v hnz hfz_eq with ⟨w₀, hnuw₀, hnvw₀, hzw₀⟩
  rcases exists_dart_oL_p1_on_z hf2 hxyz htr hfx w₀ with ⟨e', hze', hxe'⟩
  let e : Fin d := z e'
  have hze_sc : z.SameCycle w₀ e := hze'.trans ⟨1, by simp [e]⟩
  have hoze : oL z e = z₀ := by rw [← oL_of_sameCycle hze_sc, hzw₀]
  have hye_sc : x.SameCycle e' (y e) := by
    have h1 : x (y e) = e' := by
      have hmul : (x * y) e = z⁻¹ e := by
        have := congrArg (fun p : Perm (Fin d) => p e) (eq_inv_of_mul_eq_one_left hxyz)
        simpa [Perm.mul_apply] using this
      simpa [Perm.mul_apply, e] using hmul
    exact SameCycle.symm ⟨1, by simpa using h1⟩
  have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hye_sc, hxe']
  have hneu : ¬ z.SameCycle e u := fun h => hnuw₀ (hze_sc.trans h).symm
  have hnev : ¬ z.SameCycle e v := fun h => hnvw₀ (hze_sc.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_other, _, _⟩
  let sw := swap e.succ (0 : Fin (d + 1))
  let ty := swap (y e).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty
  let y1 := ext0 y
  let z1 := sw * ext0 z
  have hfx1' : fullCycleType x1 = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hox, hfx] at hfx1
    have hc : fullCycleType x1 + {f} = ((f + 1) ::ₘ Multiset.replicate (d - f) 1) + {f} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1' : fullCycleType y1 = 1 ::ₘ B := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C' := by
    rw [hoze, hfz] at hfz1
    have hc : fullCycleType z1 + {z₀} = (K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C') + {z₀} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hnu_ye : ¬ (ext0 x).SameCycle (y e).succ u.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) u).mp h); omega
  have hnu_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero x u h.symm
  have hnv_ye : ¬ (ext0 x).SameCycle (y e).succ v.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) v).mp h); omega
  have hnv_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) v.succ := fun h => ext0_not_sameCycle_zero x v h.symm
  have hxu1 : oL x1 u.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_oL_succ, hxu]
  have hxv1 : oL x1 v.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnv_ye hnv_0, ext0_oL_succ, hxv]
  have hnx1 : ¬ x1.SameCycle u.succ v.succ := by
    rw [sameCycle_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_sameCycle_succ]; exact hnx
  have hzu1 : oL z1 u.succ = K₁ := by rw [(hz_other u hneu).1, hzu]
  have hzv1 : oL z1 v.succ = K₂ := by rw [(hz_other v hnev).1, hzv]
  have hnz1 : ¬ z1.SameCycle u.succ v.succ := by
    have h1 : ¬ (ext0 z).SameCycle e.succ u.succ := fun h => hneu ((ext0_sameCycle_succ z e u).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
    rw [sameCycle_swap_mul_other (ext0 z) h1 h2, ext0_sameCycle_succ]; exact hnz
  exact ⟨x1, y1, z1, u.succ, v.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hxv1, hnx1, hzu1, hzv1, hnz1⟩

/-! ### Section 3: Universal Two-Fixed-Point Multi-Tree Theorem (`universal_multiTree_twoFixedAt`) -/

/-- Symmetry of `HasTwoDarts` in `(K₁, K₂)` when `a₁ = a₂ = 1`. -/
private lemma hasTwoDarts_11_swap_K {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₂ ::ₘ K₁ ::ₘ C') 1 1 K₂ K₁ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  refine ⟨x, y, z, v, u, hxyz, htr, hfx, hfy, ?_, hxv, hxu, fun h => hnx h.symm, hzv, hzu, fun h => hnz h.symm⟩
  rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- Prefix dichotomy on a positive list: either an exact split `P ++ Q` with `P.sum = K`,
    or a strict crossing `P ++ W :: Q` with `P.sum < K < P.sum + W`. -/
private lemma list_prefix_split :
    ∀ (L : List ℕ) {K : ℕ}, 1 ≤ K → K < L.sum →
    (∃ P Q : List ℕ, L = P ++ Q ∧ P.sum = K ∧ P ≠ [] ∧ Q ≠ []) ∨
    (∃ (P Q : List ℕ) (W : ℕ), L = P ++ W :: Q ∧ P.sum < K ∧ K < P.sum + W) := by
  intro L
  induction L with
  | nil => intro K hK hlt; simp at hlt
  | cons a t ih =>
    intro K hK hlt
    simp only [List.sum_cons] at hlt
    by_cases h1 : K < a
    · exact Or.inr ⟨[], t, a, rfl, by simp; omega, by simp; omega⟩
    · by_cases h2 : K = a
      · have ht_ne : t ≠ [] := by intro h0; subst h0; simp at hlt; omega
        exact Or.inl ⟨[a], t, rfl, by simp [h2], by simp, ht_ne⟩
      · rcases ih (K := K - a) (by omega) (by omega) with
          ⟨P, Q, rfl, hPs, _, hQne⟩ | ⟨P, Q, W, rfl, hlo, hhi⟩
        · exact Or.inl ⟨a :: P, Q, rfl, by simp [hPs]; omega, by simp, hQne⟩
        · exact Or.inr ⟨a :: P, Q, W, rfl, by simp; omega, by simp; omega⟩

/-- Helper: in any multiset `B` with `r₂(B) = 1`, `B = W ::ₘ replicate (B.card - 1) 1`. -/
private lemma multiset_of_r2_eq_one {B : Multiset ℕ} (hpos : ∀ x ∈ B, 1 ≤ x)
    (hr1 : (B.filter (2 ≤ ·)).card = 1) :
    ∃ W : ℕ, 2 ≤ W ∧ B = W ::ₘ Multiset.replicate (B.card - 1) 1 ∧ B.sum = W + (B.card - 1) := by
  rcases Multiset.card_eq_one.mp hr1 with ⟨W, hW⟩
  have hWmem : W ∈ B.filter (2 ≤ ·) := by rw [hW]; exact Multiset.mem_singleton_self W
  have hWB : W ∈ B := (Multiset.mem_filter.mp hWmem).1
  have hW2 : 2 ≤ W := (Multiset.mem_filter.mp hWmem).2
  have hrest_eq1 : ∀ x ∈ B.erase W, x = 1 := by
    intro x hx
    have hxB : x ∈ B := Multiset.mem_of_mem_erase hx
    have hxpos : 1 ≤ x := hpos x hxB
    by_contra hne1
    have hx2 : 2 ≤ x := by omega
    have hcnt : 2 ≤ (B.filter (2 ≤ ·)).card := by
      have hle : ({W, x} : Multiset ℕ) ≤ B.filter (2 ≤ ·) := by
        rw [Multiset.le_iff_count]; intro a
        rw [Multiset.count_filter]
        by_cases ha : 2 ≤ a
        · rw [if_pos ha]
          have h1 : ({W, x} : Multiset ℕ) ≤ B := by
            have := Multiset.cons_le_cons W (Multiset.singleton_le.mpr hx)
            rwa [Multiset.cons_erase hWB] at this
          exact Multiset.le_iff_count.mp h1 a
        · rw [if_neg ha]
          have h0 : ({W, x} : Multiset ℕ).count a = 0 := by
            apply Multiset.count_eq_zero.mpr; intro hm
            simp at hm
            rcases hm with rfl | rfl <;> omega
          omega
      have := Multiset.card_le_card hle; simpa using this
    omega
  have hrep : B.erase W = Multiset.replicate (B.card - 1) 1 := by
    rw [Multiset.eq_replicate]
    exact ⟨multiset_card_erase_eq hWB, hrest_eq1⟩
  have hBeq : B = W ::ₘ Multiset.replicate (B.card - 1) 1 := by
    rw [← hrep, Multiset.cons_erase hWB]
  have hBsum : B.sum = W + (B.card - 1) := by
    have := congrArg Multiset.sum hBeq
    simpa [Multiset.sum_cons, Multiset.sum_replicate] using this
  exact ⟨W, hW2, hBeq, hBsum⟩

/-- Helper: `r₂(B) ≥ 2` yields two distinct elements `b₁, b₂` with `2 ≤ b₁`, `2 ≤ b₂`. -/
private lemma exists_two_ge2_of_r2_ge2 {B : Multiset ℕ} (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card) :
    ∃ b₁ b₂ : ℕ, 2 ≤ b₁ ∧ 2 ≤ b₂ ∧ ({b₁, b₂} : Multiset ℕ) ≤ B := by
  have hne : B.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨b₁, hb₁⟩
  have hb₁B : b₁ ∈ B := (Multiset.mem_filter.mp hb₁).1
  have hb₁2 : 2 ≤ b₁ := (Multiset.mem_filter.mp hb₁).2
  have hne2 : (B.filter (2 ≤ ·)).erase b₁ ≠ 0 := by
    have hc : ((B.filter (2 ≤ ·)).erase b₁).card = (B.filter (2 ≤ ·)).card - 1 :=
      multiset_card_erase_eq hb₁
    exact Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨b₂, hb₂⟩
  have hb₂2 : 2 ≤ b₂ := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hb₂)).2
  have hle : ({b₁, b₂} : Multiset ℕ) ≤ B.filter (2 ≤ ·) := by
    have := Multiset.cons_le_cons b₁ (Multiset.singleton_le.mpr hb₂)
    rwa [Multiset.cons_erase hb₁] at this
  exact ⟨b₁, b₂, hb₁2, hb₂2, hle.trans (Multiset.filter_le _ _)⟩

/-- Base `r₂(B) = 1` case of `universal_multiTree_twoFixedAt` via `hasTwoDarts_r1_1_1`. -/
private lemma twoFixed_of_r2_eq_one {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hr1 : (B.filter (2 ≤ ·)).card = 1) (hleaf : B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C') :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  rcases multiset_of_r2_eq_one hBpos hr1 with ⟨W, hW2, hBeq, hWsum⟩
  have hWd : W ≤ d := by omega
  have hsub : d - W = B.card - 1 := by omega
  have hW4 : 4 ≤ W := by omega
  let B0 : Multiset ℕ := (W - 2) ::ₘ Multiset.replicate (d - W) 1
  let C0 : Multiset ℕ := (K₁ - 1) ::ₘ (K₂ - 1) ::ₘ C'
  have hB0_pos : ∀ x ∈ B0, 0 < x := by
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hrep
    · omega
    · rw [Multiset.eq_of_mem_replicate hrep]; omega
  have hC0_pos : ∀ y ∈ C0, 0 < y := by
    intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy1
    · omega
    · rcases Multiset.mem_cons.mp hy1 with rfl | hyc
      · omega
      · exact hCpos y hyc
  have hBcard1 : 1 ≤ B.card := by
    have := congrArg Multiset.card hBeq; simp at this; omega
  have hB0_card : B0.card = B.card := by simp [B0, hsub]; omega
  have hC0_card : C0.card = C'.card + 2 := by simp [C0]
  have hB0_sum : B0.sum = d - 2 := by simp [B0, Multiset.sum_replicate]; omega
  have hC0_sum : C0.sum = d - 2 := by simp [C0]; omega
  have hgcd_le : (B0 + C0).gcd * (B0.card + C0.card - 1) ≤ d - 2 := by
    have hcf : B0.card + C0.card - 1 = f := by omega
    rw [hcf]
    rcases hleaf with hB1 | h1B | h1C
    · have hC0_eq_f : C0.card = f := by omega
      have hg : (B0 + C0).gcd ≤ C0.gcd := by
        have hgpos : 0 < C0.gcd := by
          by_contra h0
          have hg0 : C0.gcd = 0 := by omega
          have := Multiset.gcd_dvd (s := C0) (Multiset.mem_cons_self (K₁ - 1) ((K₂ - 1) ::ₘ C'))
          rw [hg0, zero_dvd_iff] at this; omega
        exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
      calc (B0 + C0).gcd * f = (B0 + C0).gcd * C0.card := by rw [hC0_eq_f]
        _ ≤ C0.gcd * C0.card := Nat.mul_le_mul_right _ hg
        _ ≤ C0.sum := multiset_gcd_mul_card_le_sum C0 hC0_pos
        _ = d - 2 := hC0_sum
    · have h1B0 : 1 ∈ B0 := by
        have hpos_sub : 0 < d - W := by
          rw [hBeq] at h1B
          rcases Multiset.mem_cons.mp h1B with hW1 | hrep
          · omega
          · have := Multiset.mem_replicate.mp hrep; omega
        exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
      have hg1 : (B0 + C0).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h1B0)))
      rw [hg1, one_mul]; omega
    · have h1C0 : 1 ∈ C0 := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h1C)
      have hg1 : (B0 + C0).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h1C0)))
      rw [hg1, one_mul]; omega
  have hmt : HasMultiTree (d - 2) B0 C0 :=
    universal_multiTree (B0.card + C0.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
      hB0_pos hC0_pos hB0_sum hC0_sum hgcd_le
  rcases hmt with ⟨x0, y0, z0, _, hxyz0, htr0, _, hfx0, hfy0, hfz0, _, _⟩
  have hcf0 : B0.card + C0.card - 1 = f := by omega
  rw [hcf0] at hfx0
  have hres := hasTwoDarts_r1_1_1 (d := d) (W₁ := W) (K₁ := K₁) (K₂ := K₂)
    (a_rem := f ::ₘ Multiset.replicate (d - 2 - f) 1) (cr := C') hW4 hWd hK₁ hK₂
    ⟨x0, y0, z0, hxyz0, htr0, hfx0, hfy0, hfz0⟩
  have hax : 1 ::ₘ 1 ::ₘ f ::ₘ Multiset.replicate (d - 2 - f) 1 = f ::ₘ Multiset.replicate (d - f) 1 := by
    have hrep : d - f = (d - 2 - f) + 2 := by omega
    rw [hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hsub, ← hBeq] at hres
  exact hres

/-- Helper: glue `T_a` (`C_a = {K₁}`) and `T_b` (`C_b = {K₂}`) from a strict split `B = B_a' + {W} + B_b'`. -/
private lemma twoFixed_star_from_split {d f K₁ K₂ W : ℕ} {Ba' Bb' : Multiset ℕ}
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBapos : ∀ x ∈ Ba', 1 ≤ x) (hBbpos : ∀ x ∈ Bb', 1 ≤ x)
    (hlo : Ba'.sum < K₁) (hhi : K₁ < Ba'.sum + W)
    (hsum : Ba'.sum + W + Bb'.sum = d) (hKsum : K₁ + K₂ = d)
    (hcard : Ba'.card + Bb'.card + 2 = f)
    (hsa : Ba'.card + 2 ≤ K₁) (hsb : Bb'.card + 2 ≤ K₂) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (W ::ₘ (Ba' + Bb')) {K₁, K₂} 1 1 K₁ K₂ := by
  let wa := K₁ - Ba'.sum
  let wb := Ba'.sum + W - K₁
  have hwa : 1 ≤ wa := by omega
  have hwb : 1 ≤ wb := by omega
  have hwab : wa + wb = W := by omega
  have h1 : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') {K₁} K₁ := by
    have := hasOneFixedOn_of_star_C (d := K₁) (B := wa ::ₘ Ba') hK₁
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxa; omega; exact hBapos x hxa)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have h2 : HasOneFixedOn K₂ (Bb'.card + 1) (wb ::ₘ Bb') {K₂} K₂ := by
    have := hasOneFixedOn_of_star_C (d := K₂) (B := wb ::ₘ Bb') hK₂
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBbpos x hxb)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) h1 h2
  have hax : ((Ba'.card + 1) + (Bb'.card + 1)) ::ₘ 1 ::ₘ 1 ::ₘ
      Multiset.replicate (K₁ + K₂ - ((Ba'.card + 1) + (Bb'.card + 1)) - 2) 1 =
      f ::ₘ Multiset.replicate (d - f) 1 := by
    have hf_eq : (Ba'.card + 1) + (Bb'.card + 1) = f := by omega
    have hrep : d - f = (K₁ + K₂ - f - 2) + 2 := by omega
    rw [hf_eq, hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hwab, add_zero] at hg
  exact hasTwoDarts_cast hKsum hg

/-- Base `C' = 0` (`C = {K₁, K₂}`) case of `universal_multiTree_twoFixedAt` (`r₂(B) ≥ 2`). -/
private lemma twoFixed_star_base {d f K₁ K₂ : ℕ} {B : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hBsum : B.sum = d) (hKsum : K₁ + K₂ = d)
    (hcard : B.card + 1 = f) (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card)
    (hnot22 : (∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂))
    (hleaf : 1 ∈ B) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
  rcases exists_two_ge2_of_r2_ge2 hr2 with ⟨b₁, b₂, hb₁2, hb₂2, hb12_le⟩
  let Bmid := B - ({b₁, b₂} : Multiset ℕ)
  have hBeq_mid : B = b₁ ::ₘ b₂ ::ₘ Bmid := by
    have h1 := multiset_add_sub_cancel_of_le hb12_le
    change ({b₁, b₂} : Multiset ℕ) + Bmid = B at h1
    rw [← h1]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  -- Check if b₁ > K₁: split with Ba' = 0, W = b₁, Bb' = b₂ ::ₘ Bmid!
  by_cases hbig : K₁ < b₁
  · have hBb_sum : (b₂ ::ₘ Bmid).sum = d - b₁ := by
      have := congrArg Multiset.sum hBeq_mid; rw [hBsum, Multiset.sum_cons] at this; omega
    have hBb_card : (b₂ ::ₘ Bmid).card = B.card - 1 := by
      have := congrArg Multiset.card hBeq_mid; rw [Multiset.card_cons] at this; omega
    have hBb_ge : (b₂ ::ₘ Bmid).card + 1 ≤ (b₂ ::ₘ Bmid).sum := by
      have hge1 : Bmid.card ≤ Bmid.sum := by
        have h1 := multiset_sum_ge_mul_card (s := Bmid) (m := 1)
          (fun x hx => hBpos x (Multiset.mem_of_le (Multiset.sub_le_self B {b₁, b₂}) hx))
        omega
      rw [Multiset.card_cons, Multiset.sum_cons]; omega
    have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
      (W := b₁) (Ba' := 0) (Bb' := b₂ ::ₘ Bmid) hK₁ hK₂
      (fun _ hx => by simp at hx)
      (fun x hx => hBpos x (by rw [hBeq_mid]; exact Multiset.mem_cons_of_mem hx))
      (by simp; omega) (by simp; omega) (by simp [hBb_sum]; omega) hKsum
      (by simp [hBb_card]; omega) (by simp; omega) (by omega)
    simpa [← hBeq_mid] using hres
  · -- Put b₁ first and b₂ last: L = b₁ :: Bmid.toList ++ [b₂]
    let L : List ℕ := b₁ :: (Bmid.toList ++ [b₂])
    have hL_coe : (L : Multiset ℕ) = B := by
      rw [hBeq_mid]; dsimp only [L]
      rw [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.coe_toList, multiset_coe_cons_eq, Multiset.coe_nil]
      simp only [← Multiset.singleton_add]; abel
    have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_coe, hBsum]
    have hL_len : L.length = B.card := by rw [← Multiset.coe_card, hL_coe]
    have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx => hBpos x (hL_coe ▸ Multiset.mem_coe.mpr hx)
    have hLlast : L.getLast? = some b₂ := by
      dsimp only [L]
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rcases list_prefix_split L (K := K₁) (by omega) (by omega) with
      ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
    · -- Exact hit: L = P ++ Q, P.sum = K₁, Q.sum = K₂, b₁ ∈ P, b₂ ∈ Q
      have hb₁P : b₁ ∈ P := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons p ps =>
          have hhd := congrArg List.head? hLPQ
          simp [L] at hhd; rw [← hhd]; exact List.mem_cons_self
      have hb₂Q : b₂ ∈ Q := by
        have hlast := congrArg List.getLast? hLPQ
        rw [List.getLast?_append_of_ne_nil _ hQne, hLlast] at hlast
        exact List.mem_of_getLast? hlast.symm
      have hP_pos : ∀ x ∈ P, 1 ≤ x := fun x hx => hL_pos x (hLPQ ▸ List.mem_append_left Q hx)
      have hQ_pos : ∀ x ∈ Q, 1 ≤ x := fun x hx => hL_pos x (hLPQ ▸ List.mem_append_right P hx)
      have hP_ge1 : P.length + 1 ≤ P.sum := by
        have h1 : ((P : Multiset ℕ).erase b₁).card ≤ ((P : Multiset ℕ).erase b₁).sum := by
          have := multiset_sum_ge_mul_card (s := (P : Multiset ℕ).erase b₁) (m := 1) (fun x hx =>
            hP_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₁P)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₁P))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs
        omega
      have hQ_ge1 : Q.length + 1 ≤ Q.sum := by
        have h1 : ((Q : Multiset ℕ).erase b₂).card ≤ ((Q : Multiset ℕ).erase b₂).sum := by
          have := multiset_sum_ge_mul_card (s := (Q : Multiset ℕ).erase b₂) (m := 1) (fun x hx =>
            hQ_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₂Q)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₂Q))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs
        omega
      have hQsum : Q.sum = K₂ := by
        have := congrArg List.sum hLPQ; rw [List.sum_append, hL_sum, hPsum] at this; omega
      have hPQlen : P.length + Q.length = B.card := by
        have := congrArg List.length hLPQ; rw [List.length_append, hL_len] at this; omega
      have hPQ_B : (P : Multiset ℕ) + (Q : Multiset ℕ) = B := by
        rw [← hL_coe, hLPQ, Multiset.coe_add]
      -- Since 1 ∈ B and b₁, b₂ ≥ 2, P and Q cannot be all equal; furthermore P.sum - P.length + Q.sum - Q.length = d - B.card ≥ 3!
      have hex_ge2 : P.length + 2 ≤ P.sum ∨ Q.length + 2 ≤ Q.sum := by omega
      have h1PQ : 1 ∈ P ∨ 1 ∈ Q := by
        rw [← hPQ_B, Multiset.mem_add] at hleaf
        exact hleaf.imp Multiset.mem_coe.mp Multiset.mem_coe.mp
      -- Helper to close via swap x ∈ P, y ∈ Q with x > y when P.length + 2 ≤ P.sum
      have hswap_gt : ∀ x ∈ P, ∀ y ∈ Q, y < x → P.length + 2 ≤ P.sum →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
        intro x hxP y hyQ hyx hPge2
        let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
        let Bb' : Multiset ℕ := (Q : Multiset ℕ).erase y
        have hBeq' : x ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B]
          have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hxP)
          have h2 := Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)
          rw [← h1, ← h2]; simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x + y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Ba', Multiset.sum_cons]; omega
        have hBb_sum : Bb'.sum = K₂ - y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hyQ))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          dsimp only [Bb']; omega
        have hBa_card : Ba'.card = P.length := by
          simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
          have := List.length_pos_of_ne_nil hPne; omega
        have hBb_card : Bb'.card = Q.length - 1 := by
          simp only [Bb', multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
        have hxle : x ≤ K₁ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
        have hyle : y ≤ K₂ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hyQ); rw [Multiset.sum_coe] at this; omega
        have hy1 : 1 ≤ y := hQ_pos y hyQ
        have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
        have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
          (W := x) (Ba' := Ba') (Bb' := Bb') hK₁ hK₂
          (fun a ha => by rcases Multiset.mem_cons.mp ha with rfl | ha'; exact hQ_pos _ hyQ; exact hP_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha')))
          (fun a ha => hQ_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha)))
          (by omega) (by omega) (by omega) hKsum (by omega) (by omega) (by omega)
        rwa [hBeq'] at hres
      have hswap_lt : ∀ x ∈ P, ∀ y ∈ Q, x < y → Q.length + 2 ≤ Q.sum →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
        intro x hxP y hyQ hxy hQge2
        let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
        let Bb' : Multiset ℕ := x ::ₘ ((Q : Multiset ℕ).erase y)
        have hBeq' : y ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B]
          have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hxP)
          have h2 := Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)
          rw [← h1, ← h2]; simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
        have hBb_sum : Bb'.sum = K₂ - y + x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hyQ))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Bb', Multiset.sum_cons]; omega
        have hBa_card : Ba'.card = P.length - 1 := by
          simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
        have hBb_card : Bb'.card = Q.length := by
          simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
          have := List.length_pos_of_ne_nil hQne; omega
        have hxle : x ≤ K₁ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
        have hyle : y ≤ K₂ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hyQ); rw [Multiset.sum_coe] at this; omega
        have hx1 : 1 ≤ x := hP_pos x hxP
        have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
        have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
          (W := y) (Ba' := Ba') (Bb' := Bb') hK₁ hK₂
          (fun a ha => hP_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha)))
          (fun a ha => by rcases Multiset.mem_cons.mp ha with rfl | ha'; exact hP_pos _ hxP; exact hQ_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha')))
          (by omega) (by omega) (by omega) hKsum (by omega) (by omega) (by omega)
        rwa [hBeq'] at hres
      rcases hex_ge2 with hPge2 | hQge2
      · by_cases hgt : ∃ x ∈ P, ∃ y ∈ Q, y < x
        · rcases hgt with ⟨x, hxP, y, hyQ, hyx⟩; exact hswap_gt x hxP y hyQ hyx hPge2
        · push Not at hgt
          -- All x ∈ P ≤ all y ∈ Q; since b₁ ∈ P (≥ 2) and 1 ∈ P ∨ 1 ∈ Q, must have 1 ∈ P and 2 ≤ all y ∈ Q!
          have h1P : 1 ∈ P := by
            rcases h1PQ with h | h
            · exact h
            · have := hgt b₁ hb₁P 1 h; omega
          have hQge2' : Q.length + 2 ≤ Q.sum := by
            by_cases hQ1 : Q.length = 1
            · cases Q with
              | nil => simp at hQ1
              | cons q0 qs =>
                cases qs with
                | cons _ _ => simp at hQ1
                | nil =>
                  simp only [List.mem_singleton] at hb₂Q; subst hb₂Q
                  by_cases hb2_3 : 3 ≤ b₂
                  · simp; omega
                  · exfalso
                    rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨_, hK23⟩
                    · rw [← hPQ_B, Multiset.mem_add] at hbB
                      rcases hbB with hbP | hbQ
                      · have := hgt b (Multiset.mem_coe.mp hbP) b₂ (by simp); omega
                      · simp at hbQ; omega
                    · simp at hQsum; omega
            · have hQlen2 : 2 ≤ Q.length := by have := List.length_pos_of_ne_nil hQne; omega
              have hall2 : ∀ y ∈ Q, 2 ≤ y := fun y hy => by have := hgt b₁ hb₁P y hy; omega
              have hmul := list_length_mul_le_sum hall2
              omega
          exact hswap_lt 1 h1P b₂ hb₂Q (by omega) hQge2'
      · by_cases hlt' : ∃ x ∈ P, ∃ y ∈ Q, x < y
        · rcases hlt' with ⟨x, hxP, y, hyQ, hxy⟩; exact hswap_lt x hxP y hyQ hxy hQge2
        · push Not at hlt'
          have h1Q : 1 ∈ Q := by
            rcases h1PQ with h | h
            · have := hlt' 1 h b₂ hb₂Q; omega
            · exact h
          have hPge2' : P.length + 2 ≤ P.sum := by
            by_cases hP1 : P.length = 1
            · cases P with
              | nil => simp at hP1
              | cons p0 ps =>
                cases ps with
                | cons _ _ => simp at hP1
                | nil =>
                  simp only [List.mem_singleton] at hb₁P; subst hb₁P
                  by_cases hb1_3 : 3 ≤ b₁
                  · simp; omega
                  · exfalso
                    rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨hK13, _⟩
                    · rw [← hPQ_B, Multiset.mem_add] at hbB
                      rcases hbB with hbP | hbQ
                      · simp at hbP; omega
                      · have := hlt' b₁ (by simp) b (Multiset.mem_coe.mp hbQ); omega
                    · simp at hPsum; omega
            · have hPlen2 : 2 ≤ P.length := by have := List.length_pos_of_ne_nil hPne; omega
              have hall2 : ∀ x ∈ P, 2 ≤ x := fun x hx => by have := hlt' x hx b₂ hb₂Q; omega
              have hmul := list_length_mul_le_sum hall2
              omega
          exact hswap_gt b₁ hb₁P 1 h1Q (by omega) hPge2'
    · -- Strict crossing: L = P ++ W :: Q, P.sum < K₁ < P.sum + W
      have hPne : P ≠ [] := by
        intro h0; subst h0; simp only [List.nil_append] at hLPQW
        have hhd := congrArg List.head? hLPQW; simp [L] at hhd
        rw [← hhd] at hhi; simp at hhi; omega
      have hb₁P : b₁ ∈ P := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons p ps =>
          have hhd := congrArg List.head? hLPQW; simp [L] at hhd; rw [← hhd]; exact List.mem_cons_self
      have hP_pos : ∀ x ∈ P, 1 ≤ x := fun x hx => hL_pos x (hLPQW ▸ List.mem_append_left _ hx)
      have hQ_pos : ∀ x ∈ Q, 1 ≤ x := fun x hx => hL_pos x (hLPQW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hP_ge1 : P.length + 1 ≤ P.sum := by
        have h1 : ((P : Multiset ℕ).erase b₁).card ≤ ((P : Multiset ℕ).erase b₁).sum := by
          have := multiset_sum_ge_mul_card (s := (P : Multiset ℕ).erase b₁) (m := 1) (fun x hx =>
            hP_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₁P)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₁P))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs; omega
      have hQ_sb : Q.length + 2 ≤ K₂ := by
        by_cases hQnil : Q = []
        · subst hQnil; simp; omega
        · have hb₂Q : b₂ ∈ Q := by
            have hlast := congrArg List.getLast? hLPQW
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hQnil, hLlast] at hlast
            exact List.mem_of_getLast? hlast.symm
          have hQ_ge1 : Q.length + 1 ≤ Q.sum := by
            have h1 : ((Q : Multiset ℕ).erase b₂).card ≤ ((Q : Multiset ℕ).erase b₂).sum := by
              have := multiset_sum_ge_mul_card (s := (Q : Multiset ℕ).erase b₂) (m := 1) (fun x hx =>
                hQ_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
              omega
            have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₂Q)
            have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₂Q))
            simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs; omega
          have hsum_all := congrArg List.sum hLPQW
          rw [hL_sum, List.sum_append, List.sum_cons] at hsum_all
          omega
      have hBeq' : W ::ₘ ((P : Multiset ℕ) + (Q : Multiset ℕ)) = B := by
        rw [← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
        simp only [← Multiset.singleton_add]; abel
      have hsum_all := congrArg List.sum hLPQW
      rw [hL_sum, List.sum_append, List.sum_cons] at hsum_all
      have hlen_all := congrArg List.length hLPQW
      rw [hL_len, List.length_append, List.length_cons] at hlen_all
      have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
        (W := W) (Ba' := (P : Multiset ℕ)) (Bb' := (Q : Multiset ℕ)) hK₁ hK₂
        (fun x hx => hP_pos x (Multiset.mem_coe.mp hx))
        (fun x hx => hQ_pos x (Multiset.mem_coe.mp hx))
        (by rw [Multiset.sum_coe]; exact hlo) (by rw [Multiset.sum_coe]; exact hhi)
        (by simp only [Multiset.sum_coe]; omega) hKsum
        (by simp only [Multiset.coe_card]; omega)
        (by simp only [Multiset.coe_card]; omega)
        (by simp only [Multiset.coe_card]; exact hQ_sb)
      rwa [hBeq'] at hres

/-- Helper: glue `T_a` (`C_a = {K₁}`, star) and `T_b` (`C_b = K₂ ::ₘ C'`, leaf-guarded or `|B_b| = 1`)
    from a split `B = Ba' + {W} + Bb'`. -/
private lemma twoFixed_star_leaf_split {d f K₁ K₂ W : ℕ} {Ba' Bb' C' : Multiset ℕ}
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂) (hC'ne : C' ≠ 0)
    (hBapos : ∀ x ∈ Ba', 1 ≤ x) (hBbpos : ∀ x ∈ Bb', 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hlo : Ba'.sum < K₁) (hhi : K₁ < Ba'.sum + W)
    (hsumB : Ba'.sum + W + Bb'.sum = d) (hsumC : K₁ + K₂ + C'.sum = d)
    (hcard : Ba'.card + Bb'.card + C'.card + 2 = f)
    (hsa : Ba'.card + 2 ≤ K₁) (hsb : Bb'.card + C'.card + 2 ≤ d - K₁)
    (hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - K₁) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + K₂ ∧
      (1 ∈ ((Ba'.sum + W - K₁) ::ₘ Bb').erase w ∨ 1 ∈ C')) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (W ::ₘ (Ba' + Bb')) (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  let wa := K₁ - Ba'.sum
  let wb := Ba'.sum + W - K₁
  have hwa : 1 ≤ wa := by omega
  have hwb : 1 ≤ wb := by omega
  have hwab : wa + wb = W := by omega
  have h1 : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') {K₁} K₁ := by
    have := hasOneFixedOn_of_star_C (d := K₁) (B := wa ::ₘ Ba') hK₁
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxa; omega; exact hBapos x hxa)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have h2 : HasOneFixedOn (d - K₁) (Bb'.card + C'.card + 1) (wb ::ₘ Bb') (K₂ ::ₘ C') K₂ := by
    rcases hTb_ok with rfl | ⟨w, hwB, hw2, hwK, hleaf⟩
    · have hwb_eq : wb = d - K₁ := by simp at hsumB; omega
      rw [hwb_eq]
      have := hasOneFixedOn_of_star_B (d := d - K₁) (K := K₂) (C' := C') hK₂ hCpos (by omega) (by simp at hsb; omega)
      simpa using this
    · have hBb_pos' : ∀ x ∈ (wb ::ₘ Bb'), 0 < x := fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBbpos x hxb
      have hBb_eq : w ::ₘ (wb ::ₘ Bb').erase w = wb ::ₘ Bb' := Multiset.cons_erase hwB
      have hC'card : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
      have hB'card : ((wb ::ₘ Bb').erase w).card = Bb'.card := by
        rw [multiset_card_erase_eq hwB, Multiset.card_cons]; omega
      have hB'sum : w + ((wb ::ₘ Bb').erase w).sum = d - K₁ := by
        have := congrArg Multiset.sum hBb_eq; rw [Multiset.sum_cons, Multiset.sum_cons] at this; omega
      by_cases hBb0 : Bb' = 0
      · subst hBb0
        have hwb_eq : wb = d - K₁ := by simp at hsumB; omega
        rw [hwb_eq]
        have := hasOneFixedOn_of_star_B (d := d - K₁) (K := K₂) (C' := C') hK₂ hCpos (by omega) (by simp at hsb; omega)
        simpa using this
      · have hBb_card1 : 1 ≤ Bb'.card := Multiset.card_pos.mpr hBb0
        rw [← hBb_eq]
        exact hasOneFixedOn_of_leaf (d := d - K₁) (f := Bb'.card + C'.card + 1) (w := w) (K := K₂)
          (B' := (wb ::ₘ Bb').erase w) (C' := C') (by omega) hsb hw2 hK₂ hwK
          (fun x hx => hBb_pos' x (Multiset.mem_of_mem_erase hx)) hCpos
          (by omega) hB'sum (by omega) hleaf
  have h1' : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') (K₁ ::ₘ 0) K₁ := h1
  have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) h1' h2
  have hK1_le : K₁ ≤ d := by omega
  have hd_eq : K₁ + (d - K₁) = d := by omega
  have hax : ((Ba'.card + 1) + (Bb'.card + C'.card + 1)) ::ₘ 1 ::ₘ 1 ::ₘ
      Multiset.replicate (K₁ + (d - K₁) - ((Ba'.card + 1) + (Bb'.card + C'.card + 1)) - 2) 1 =
      f ::ₘ Multiset.replicate (d - f) 1 := by
    have hf_eq : (Ba'.card + 1) + (Bb'.card + C'.card + 1) = f := by omega
    have hrep : d - f = (d - f - 2) + 2 := by omega
    rw [hf_eq, hd_eq, hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hwab, zero_add] at hg
  exact hasTwoDarts_cast hd_eq hg

/-- Subcase 2b (`C'.count 1 = 1`, `1 ∉ B`, `2 ∉ B`, `r₂(B) ≥ 2`, so every `b ∈ B` has `3 ≤ b`). -/
private lemma twoFixed_case2b {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (_hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBall3 : ∀ x ∈ B, 3 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (_hBcard2 : 2 ≤ B.card) (h1C : 1 ∈ C') (hc1C : C'.count 1 = 1) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  have hC'ne : C' ≠ 0 := fun h0 => by rw [h0] at h1C; simp at h1C
  let Cr1 := C'.erase 1
  have hC'eq : 1 ::ₘ Cr1 = C' := Multiset.cons_erase h1C
  have hCr1_ge2 : ∀ y ∈ Cr1, 2 ≤ y := by
    intro y hy
    have hypos := hCpos y (Multiset.mem_of_mem_erase hy)
    by_contra hlt
    have hy1 : y = 1 := by omega
    subst hy1
    have hcnt : 2 ≤ C'.count 1 := by
      dsimp only [Cr1] at hy
      have h1 := Multiset.count_erase_self 1 C'
      have h2 := Multiset.count_pos.mpr hy
      omega
    omega
  have hC'_ge : 2 * C'.card - 1 ≤ C'.sum := by
    have h2 : 2 * Cr1.card ≤ Cr1.sum := by
      have := multiset_sum_ge_mul_card hCr1_ge2; omega
    have hc := congrArg Multiset.card hC'eq; rw [Multiset.card_cons] at hc
    have hs := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at hs
    omega
  -- Helper: any strict split `B = Ba' + {W} + Bb'` at `Ka` (with `Kb` on `T_b`) closes immediately!
  have hstrict : ∀ (Ka Kb W : ℕ) (Ba' Bb' : Multiset ℕ),
      2 ≤ Ka → 2 ≤ Kb → Ka + Kb + C'.sum = d →
      W ::ₘ (Ba' + Bb') = B → Ba'.sum < Ka → Ka < Ba'.sum + W →
      Ba'.card + 2 ≤ Ka →
      HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
    intro Ka Kb W Ba' Bb' hKa hKb hKsum' hBeq hlo hhi hsa
    have hBapos : ∀ x ∈ Ba', 3 ≤ x := fun x hx =>
      hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hBbpos : ∀ x ∈ Bb', 3 ≤ x := fun x hx =>
      hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    have hsumB : Ba'.sum + W + Bb'.sum = d := by
      have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
    have hcardB : Ba'.card + Bb'.card + 1 = B.card := by
      have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
    have hBb_3 : 3 * Bb'.card ≤ Bb'.sum := by
      have := multiset_sum_ge_mul_card hBbpos; omega
    have hsb : Bb'.card + C'.card + 2 ≤ d - Ka := by
      have h1 : d - Ka = Kb + C'.sum := by omega
      have h2 : d - Ka = (Ba'.sum + W - Ka) + Bb'.sum := by omega
      have hCcard1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
      by_cases hBb0 : Bb' = 0
      · subst hBb0; simp only [Multiset.card_zero, zero_add]; omega
      · have hBb1 : 1 ≤ Bb'.card := Multiset.card_pos.mpr hBb0
        omega
    have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + Kb ∧
        (1 ∈ ((Ba'.sum + W - Ka) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
      by_cases hBb0 : Bb' = 0
      · exact Or.inl hBb0
      · right
        rcases Multiset.exists_mem_of_ne_zero hBb0 with ⟨w, hwBb⟩
        have hw3 : 3 ≤ w := hBbpos w hwBb
        exact ⟨w, Multiset.mem_cons_of_mem hwBb, by omega, by omega, Or.inr h1C⟩
    have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
      (W := W) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa hKb hC'ne
      (fun x hx => by have := hBapos x hx; omega) (fun x hx => by have := hBbpos x hx; omega) hCpos
      hlo hhi hsumB hKsum' (by omega) hsa hsb hTb_ok
    rwa [hBeq] at hres
  -- Prefix split of B.toList at K₁
  let L := B.toList
  have hL_coe : (L : Multiset ℕ) = B := Multiset.coe_toList B
  have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_coe, hBsum]
  rcases list_prefix_split L (K := K₁) (by omega) (by omega) with
    ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
  · -- Exact hit L = P ++ Q with P.sum = K₁
    have hPQ_B : (P : Multiset ℕ) + (Q : Multiset ℕ) = B := by rw [← hL_coe, hLPQ, Multiset.coe_add]
    have hP3 : ∀ x ∈ P, 3 ≤ x := fun x hx => hBall3 x (hPQ_B ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
    have hQ3 : ∀ y ∈ Q, 3 ≤ y := fun y hy => hBall3 y (hPQ_B ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
    by_cases hne_const : ∃ x ∈ P, ∃ y ∈ Q, x ≠ y
    · rcases hne_const with ⟨x, hxP, y, hyQ, hxy⟩
      have hxle : x ≤ K₁ := by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
      have hP_3 : 3 * P.length ≤ P.sum := by
        have := list_length_mul_le_sum hP3; omega
      have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · -- x < y: Ba' = P \ {x}, W = y, Bb' = x :: (Q \ {y})
        let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
        let Bb' : Multiset ℕ := x ::ₘ ((Q : Multiset ℕ).erase y)
        have hBeq : y ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
            ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
        have hBa_card : Ba'.card = P.length - 1 := by
          simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
        exact hstrict K₁ K₂ y Ba' Bb' hK₁ hK₂ hCsum hBeq (by have := hP3 x hxP; omega) (by omega) (by omega)
      · -- y < x: Ba' = y :: (P \ {x}), W = x, Bb' = Q \ {y}
        let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
        let Bb' : Multiset ℕ := (Q : Multiset ℕ).erase y
        have hBeq : x ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
            ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x + y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Ba', Multiset.sum_cons]; omega
        have hBa_card : Ba'.card = P.length := by
          simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
          omega
        exact hstrict K₁ K₂ x Ba' Bb' hK₁ hK₂ hCsum hBeq (by omega) (by have := hQ3 y hyQ; omega) (by omega)
    · -- Constant B = replicate m w (w ≥ 3) and w ∣ K₁!
      push Not at hne_const
      rcases List.exists_mem_of_ne_nil P hPne with ⟨w, hwP⟩
      rcases List.exists_mem_of_ne_nil Q hQne with ⟨q0, hq0Q⟩
      have hwq0 : w = q0 := hne_const w hwP q0 hq0Q
      have hB_const : ∀ z ∈ B, z = w := by
        intro z hz; rw [← hPQ_B, Multiset.mem_add] at hz
        rcases hz with hzP | hzQ
        · exact (hne_const z (Multiset.mem_coe.mp hzP) q0 hq0Q).trans hwq0.symm
        · exact (hne_const w hwP z (Multiset.mem_coe.mp hzQ)).symm
      have hB_rep : B = Multiset.replicate B.card w := Multiset.eq_replicate.mpr ⟨rfl, hB_const⟩
      have hw3 : 3 ≤ w := hBall3 w (hPQ_B ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hwP)))
      have hd_mw : d = B.card * w := by
        have := congrArg Multiset.sum hB_rep; simp [Multiset.sum_replicate, hBsum] at this; omega
      have hK1_eq : K₁ = P.length * w := by
        have hP_const : ∀ x ∈ P, x = w := fun x hx => (hne_const x hx q0 hq0Q).trans hwq0.symm
        have hP_rep : (P : Multiset ℕ) = Multiset.replicate P.length w :=
          Multiset.eq_replicate.mpr ⟨by simp, fun x hx => hP_const x (Multiset.mem_coe.mp hx)⟩
        have := congrArg Multiset.sum hP_rep; simp [Multiset.sum_replicate, Multiset.sum_coe, hPsum] at this; omega
      have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
      -- Check if w ∣ K₂
      by_cases hwK2 : w ∣ K₂
      · -- Both w ∣ K₁ and w ∣ K₂! Split at da = K₁ + 1 with C_a = {K₁, 1} and C_b = K₂ :: Cr1!
        rcases hwK2 with ⟨k2, hk2⟩
        have hk2_pos : 1 ≤ k2 := by
          by_contra h0
          have hk2_0 : k2 = 0 := by omega
          subst hk2_0; simp at hk2; omega
        have hCr1_ne : Cr1 ≠ 0 := by
          intro h0
          have hC1 : C' = {1} := by rw [← hC'eq, h0]; rfl
          rw [hC1, Multiset.sum_singleton] at hCsum
          have hmod : (P.length * w + w * k2 + 1) % w = 1 := by
            have : P.length * w + w * k2 + 1 = (P.length + k2) * w + 1 := by ring
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hmod0 : d % w = 0 := by rw [hd_mw, Nat.mul_mod_left]
          have hdeq : P.length * w + w * k2 + 1 = d := by omega
          rw [hdeq, hmod0] at hmod; omega
        have hk_lt : P.length + 1 < B.card := by
          have hCr1_sum : 2 ≤ Cr1.sum := by
            rcases Multiset.exists_mem_of_ne_zero hCr1_ne with ⟨z, hz⟩
            exact le_trans (hCr1_ge2 z hz) (Multiset.le_sum_of_mem hz)
          have hC'sum_eq : C'.sum = 1 + Cr1.sum := by
            have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega
          have hlt_mul : (P.length + 1) * w < B.card * w := by
            have hmul_add : (P.length + 1) * w = P.length * w + w := by ring
            have h1 : P.length * w + w * k2 + 1 + Cr1.sum = B.card * w := by omega
            have h2 : w ≤ w * k2 := Nat.le_mul_of_pos_right w hk2_pos
            omega
          exact Nat.lt_of_mul_lt_mul_right hlt_mul
        -- Build T_a (da = K₁ + 1, fa = P.length + 2, Ba = 1 :: replicate P.length w, Ca = {K₁, 1})
        let Ba_a : Multiset ℕ := 1 ::ₘ Multiset.replicate P.length w
        have hP3w : 3 * P.length ≤ P.length * w := by
          have := Nat.mul_le_mul_left P.length hw3; omega
        have hTa : HasOneFixedOn (K₁ + 1) (P.length + 2) Ba_a (K₁ ::ₘ {1}) K₁ := by
          have hBa_eq : w ::ₘ (1 ::ₘ Multiset.replicate (P.length - 1) w) = Ba_a := by
            have hrep : P.length = (P.length - 1) + 1 := by omega
            dsimp [Ba_a]; conv_rhs => rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
            simp only [← Multiset.singleton_add]; abel
          rw [← hBa_eq]
          exact hasOneFixedOn_of_leaf (d := K₁ + 1) (f := P.length + 2) (w := w) (K := K₁)
            (B' := 1 ::ₘ Multiset.replicate (P.length - 1) w) (C' := {1})
            (by omega) (by omega)
            (by omega) hK₁ (by omega)
            (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hrep; omega; rw [Multiset.eq_of_mem_replicate hrep]; omega)
            (fun y hy => by rw [Multiset.mem_singleton.mp hy]; omega)
            (by simp; omega)
            (by
              simp [Multiset.sum_replicate]
              have hmul : (P.length - 1) * w + w = P.length * w := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hPlen1]
              omega)
            (by simp) (Or.inr (Multiset.mem_singleton_self 1))
        -- Build T_b (db = d - K₁ - 1, fb = (B.card - P.length) + Cr1.card, Bb = (w - 1) :: replicate (B.card - P.length - 1) w, Cb = K₂ :: Cr1)
        let m2 := B.card - P.length
        let Bb_rem : Multiset ℕ := Multiset.replicate (m2 - 1) w
        have hm2_ge2 : 2 ≤ m2 := by omega
        have hdb_eq : d - (K₁ + 1) = m2 * w - 1 := by
          have : m2 * w + P.length * w = B.card * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        have hCr1_card_eq : Cr1.card = C'.card - 1 := by
          have := congrArg Multiset.card hC'eq; rw [Multiset.card_cons] at this; omega
        have hCr1_2 : 2 * Cr1.card ≤ Cr1.sum := by
          have := multiset_sum_ge_mul_card hCr1_ge2; omega
        have hdb_K2 : d - (K₁ + 1) = K₂ + Cr1.sum := by
          have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega
        have hK2w : w ≤ K₂ := by rw [hk2]; exact Nat.le_mul_of_pos_right w hk2_pos
        have hm2_3 : 3 * m2 ≤ m2 * w := by
          have := Nat.mul_le_mul_left m2 hw3; omega
        have hmw : m2 * 2 + (w - 2) * 2 ≤ m2 * w := by
          have hm2_eq : m2 = (m2 - 2) + 2 := by omega
          have hw_eq : w = (w - 2) + 2 := by omega
          have h3 : (m2 - 2) * (w - 2) + 2 * ((m2 - 2) + 2) + 2 * ((w - 2) + 2) =
              ((m2 - 2) + 2) * ((w - 2) + 2) + 4 := by ring
          rw [← hm2_eq, ← hw_eq] at h3
          omega
        have hsb_w : w - 1 ≤ (d - (K₁ + 1)) - (m2 + Cr1.card) + 1 := by omega
        have hgcd_Tb : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd * (m2 + Cr1.card - 1) ≤ (d - (K₁ + 1)) - (w - 1) := by
          have hw_in : w ∈ Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1) :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
          have hkw_in : K₂ - (w - 1) ∈ Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1) :=
            Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
          have hdg1 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ w := Multiset.gcd_dvd hw_in
          have hdg2 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ K₂ - (w - 1) := Multiset.gcd_dvd hkw_in
          have hdg_K2 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ K₂ := by
            conv_rhs => rw [hk2]
            exact dvd_mul_of_dvd_left hdg1 k2
          have hdg_1 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ 1 := by
            have heq : (K₂ - (w - 1)) + w = K₂ + 1 := by omega
            have hsum_d := dvd_add hdg2 hdg1
            rw [heq] at hsum_d
            exact (Nat.dvd_add_right hdg_K2).mp hsum_d
          rw [Nat.eq_one_of_dvd_one hdg_1, one_mul]; omega
        have hTb : HasOneFixedOn (d - (K₁ + 1)) (m2 + Cr1.card) ((w - 1) ::ₘ Bb_rem) (K₂ ::ₘ Cr1) K₂ := by
          exact hasOneFixedOn_of_iter_opA_1v (d := d - (K₁ + 1)) (f := m2 + Cr1.card) (w := w - 1) (K := K₂)
            (B' := Bb_rem) (C' := Cr1) (by omega) (by omega) (by omega) (by simp [Bb_rem]; omega)
            hsb_w (by intro h0; have := congrArg Multiset.card h0; simp [Bb_rem] at this; omega)
            (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
            (fun y hy => by have := hCr1_ge2 y hy; omega)
            (by
              simp [Bb_rem, Multiset.sum_replicate]
              have hmul : (m2 - 1) * w + w = m2 * w := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              omega)
            hdb_K2.symm hgcd_Tb
        have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) hTa hTb
        have hd_eq : (K₁ + 1) + (d - (K₁ + 1)) = d := by omega
        have hf_eq : (P.length + 2) + (m2 + Cr1.card) = f := by
          have := Multiset.card_pos.mpr hC'ne
          dsimp only [m2]; omega
        have hax : ((P.length + 2) + (m2 + Cr1.card)) ::ₘ 1 ::ₘ 1 ::ₘ
            Multiset.replicate ((K₁ + 1) + (d - (K₁ + 1)) - ((P.length + 2) + (m2 + Cr1.card)) - 2) 1 =
            f ::ₘ Multiset.replicate (d - f) 1 := by
          have hrep : d - f = (d - f - 2) + 2 := by omega
          rw [hf_eq, hd_eq, hrep, Multiset.replicate_add]
          have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
          rw [h2r]; simp only [← Multiset.singleton_add]; abel
        have hBy : (1 + (w - 1)) ::ₘ (Multiset.replicate P.length w + Bb_rem) = B := by
          rw [show 1 + (w - 1) = w by omega, hB_rep]
          dsimp [Bb_rem]; rw [← Multiset.replicate_add]
          have hlen : B.card = (P.length + (m2 - 1)) + 1 := by omega
          conv_rhs => rw [hlen, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
        have hCz : K₁ ::ₘ K₂ ::ₘ ({1} + Cr1) = K₁ ::ₘ K₂ ::ₘ C' := by
          rw [Multiset.singleton_add, hC'eq]
        rw [hax, hBy, hCz] at hg
        exact hasTwoDarts_cast hd_eq hg
      · -- ¬ (w ∣ K₂): prefix split of L = B.toList at K₂ MUST be strict!
        rcases list_prefix_split L (K := K₂) (by omega) (by omega) with
          ⟨P2, Q2, hLPQ2, hP2sum, _, _⟩ | ⟨P2, Q2, W2, hLPQW2, hlo2, hhi2⟩
        · exfalso
          have hP2_const : ∀ x ∈ P2, x = w := fun x hx =>
            hB_const x (hL_coe ▸ Multiset.mem_coe.mpr (hLPQ2 ▸ List.mem_append_left _ hx))
          have hP2_rep : (P2 : Multiset ℕ) = Multiset.replicate P2.length w :=
            Multiset.eq_replicate.mpr ⟨by simp, fun x hx => hP2_const x (Multiset.mem_coe.mp hx)⟩
          have hsum2 := congrArg Multiset.sum hP2_rep
          simp [Multiset.sum_replicate, Multiset.sum_coe, hP2sum] at hsum2
          exact hwK2 ⟨P2.length, by rw [hsum2, Nat.mul_comm]⟩
        · have hBeq2 : W2 ::ₘ ((P2 : Multiset ℕ) + (Q2 : Multiset ℕ)) = B := by
            rw [← hL_coe, hLPQW2, ← Multiset.coe_add, multiset_coe_cons_eq]
            simp only [← Multiset.singleton_add]; abel
          have hP2_3 : 3 * P2.length ≤ P2.sum := by
            have h3 : ∀ x ∈ P2, 3 ≤ x := fun x hx =>
              hBall3 x (hBeq2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
            have := list_length_mul_le_sum h3; omega
          have hres := hstrict K₂ K₁ W2 (P2 : Multiset ℕ) (Q2 : Multiset ℕ) hK₂ hK₁ (by omega) hBeq2
            (by rw [Multiset.sum_coe]; exact hlo2) (by rw [Multiset.sum_coe]; exact hhi2)
            (by simp only [Multiset.coe_card]; omega)
          exact hasTwoDarts_11_swap_K hres
  · -- Strict crossing L = P ++ W :: Q at K₁
    have hBeq : W ::ₘ ((P : Multiset ℕ) + (Q : Multiset ℕ)) = B := by
      rw [← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
      simp only [← Multiset.singleton_add]; abel
    have hP3 : 3 * P.length ≤ P.sum := by
      have h3 : ∀ x ∈ P, 3 ≤ x := fun x hx =>
        hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
      have := list_length_mul_le_sum h3; omega
    exact hstrict K₁ K₂ W (P : Multiset ℕ) (Q : Multiset ℕ) hK₁ hK₂ hCsum hBeq
      (by rw [Multiset.sum_coe]; exact hlo) (by rw [Multiset.sum_coe]; exact hhi)
      (by simp only [Multiset.coe_card]; omega)

/-- Subcase 3b (`B.count 1 = 1`, `1 ∉ C'`, `2 ∉ C'`, `r₂(B) ≥ 2`, `C' ≠ 0`, so every `z ∈ C'` has `3 ≤ z`). -/
private lemma twoFixed_case3b {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCall3 : ∀ y ∈ C', 3 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card) (hC'ne : C' ≠ 0)
    (hnot22 : (∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂))
    (h22ok : K₁ = 2 ∧ K₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w)
    (h1B : 1 ∈ B) (hc1B : B.count 1 = 1) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  let B2 := B.erase 1
  have hBeq1 : 1 ::ₘ B2 = B := Multiset.cons_erase h1B
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := by
    intro x hx
    have hxpos := hBpos x (Multiset.mem_of_mem_erase hx)
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    have hcnt : 2 ≤ B.count 1 := by
      dsimp only [B2] at hx
      have h1 := Multiset.count_erase_self 1 B
      have h2 := Multiset.count_pos.mpr hx
      omega
    omega
  have hB2_sum : B2.sum = d - 1 := by
    have := congrArg Multiset.sum hBeq1; rw [Multiset.sum_cons, hBsum] at this; omega
  have hB2_card : B2.card = B.card - 1 := multiset_card_erase_eq h1B
  have hB2_card2 : 2 ≤ B2.card := by
    have hle : B.filter (2 ≤ ·) ≤ B2 := by
      rw [Multiset.le_iff_count]; intro x
      rw [Multiset.count_filter]; split_ifs with h2
      · rw [show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
      · omega
    have := Multiset.card_le_card hle; omega
  have hC'_3 : 3 * C'.card ≤ C'.sum := by
    have := multiset_sum_ge_mul_card hCall3; omega
  have hC'card1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
  -- Subcase 3b-i: K₁ = 2 ∧ K₂ = 2
  by_cases h22 : K₁ = 2 ∧ K₂ = 2
  · rcases h22 with ⟨rfl, rfl⟩
    have hpick : ∃ b₀ ∈ B2, 3 ≤ b₀ ∧ (5 ≤ b₀ ∨ ∃ b₁ ∈ B2.erase b₀, 3 ≤ b₁) := by
      rcases h22ok ⟨rfl, rfl⟩ with h3card | ⟨w, hwB, hw5⟩
      · have hne1 : B.filter (3 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
        rcases Multiset.exists_mem_of_ne_zero hne1 with ⟨b₀, hb₀⟩
        have hb₀B : b₀ ∈ B := (Multiset.mem_filter.mp hb₀).1
        have hb₀3 : 3 ≤ b₀ := (Multiset.mem_filter.mp hb₀).2
        have hb₀B2 : b₀ ∈ B2 := (Multiset.mem_erase_of_ne (by omega)).mpr hb₀B
        have hne2 : (B.filter (3 ≤ ·)).erase b₀ ≠ 0 := by
          have := multiset_card_erase_eq hb₀; exact Multiset.card_pos.mp (by omega)
        rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨b₁, hb₁⟩
        have hb₁3 : 3 ≤ b₁ := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hb₁)).2
        have hb₁B2 : b₁ ∈ B2.erase b₀ := by
          have hle : (B.filter (3 ≤ ·)).erase b₀ ≤ B2.erase b₀ := by
            rw [Multiset.le_iff_count]; intro x
            rw [multiset_count_erase, multiset_count_erase]
            split_ifs
            · apply Nat.sub_le_sub_right
              rw [Multiset.count_filter, if_pos hb₀3, show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
            · rw [Multiset.count_filter]; split_ifs with h3
              · rw [show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
              · omega
          exact Multiset.mem_of_le hle hb₁
        exact ⟨b₀, hb₀B2, hb₀3, Or.inr ⟨b₁, hb₁B2, hb₁3⟩⟩
      · have hwB2 : w ∈ B2 := (Multiset.mem_erase_of_ne (by omega)).mpr hwB
        exact ⟨w, hwB2, by omega, Or.inl hw5⟩
    rcases hpick with ⟨b₀, hb₀B2, hb₀3, hgood⟩
    let Bb' : Multiset ℕ := 1 ::ₘ B2.erase b₀
    have hBeq : b₀ ::ₘ (0 + Bb') = B := by
      rw [zero_add, ← hBeq1, ← Multiset.cons_erase hb₀B2]
      simp only [Bb', ← Multiset.singleton_add]; abel
    have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (0 + b₀ - 2) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + 2 ∧
        (1 ∈ ((0 + b₀ - 2) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
      right
      rw [zero_add]
      rcases hgood with h5 | ⟨b₁, hb₁, hb₁3⟩
      · refine ⟨b₀ - 2, Multiset.mem_cons_self _ _, by omega, by omega, Or.inl ?_⟩
        rw [Multiset.erase_cons_head]; exact Multiset.mem_cons_self 1 _
      · refine ⟨b₁, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hb₁), by omega, by omega, Or.inl ?_⟩
        rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ b₁)]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _)
    have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := 2) (K₂ := 2)
      (W := b₀) (Ba' := 0) (Bb' := Bb') (C' := C') (by omega) (by omega) hC'ne
      (fun _ hx => by simp at hx)
      (fun x hx => hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (by simpa using hx)))
      (fun y hy => by have := hCall3 y hy; omega)
      (by simp) (by simp; omega)
      (by have := congrArg Multiset.sum hBeq; rw [zero_add, Multiset.sum_cons, hBsum] at this; simp; omega)
      hCsum
      (by have := congrArg Multiset.card hBeq; rw [zero_add, Multiset.card_cons] at this; simp; omega)
      (by simp)
      (by have := congrArg Multiset.card hBeq; rw [zero_add, Multiset.card_cons] at this; omega)
      (by simpa using hTb_ok)
    rwa [hBeq] at hres
  · -- Subcase 3b-ii: max(K₁, K₂) ≥ 3; orient so 3 ≤ Kb!
    have hsolve : ∀ (Ka Kb : ℕ), 2 ≤ Ka → 3 ≤ Kb → Ka + Kb + C'.sum = d →
        (Ka = K₁ ∨ Ka = K₂) →
        HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
      intro Ka Kb hKa hKb hKsum' hKa_in
      -- Helper: any split B = W ::ₘ (Ba' + Bb') with 1 ∈ Bb', Ba' positive, Ba'.sum < Ka < Ba'.sum + W,
      -- Ba'.card + 2 ≤ Ka, and Bb'.card + C'.card + 2 ≤ d - Ka closes immediately!
      have hclose_1Bb : ∀ (W : ℕ) (Ba' Bb' : Multiset ℕ),
          W ::ₘ (Ba' + Bb') = B → 1 ∈ Bb' →
          Ba'.sum < Ka → Ka < Ba'.sum + W →
          Ba'.card + 2 ≤ Ka → Bb'.card + C'.card + 2 ≤ d - Ka →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
        intro W Ba' Bb' hBeq h1Bb hlo hhi hsa hsb
        have hsumB : Ba'.sum + W + Bb'.sum = d := by
          have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
        have hcardB : Ba'.card + Bb'.card + 1 = B.card := by
          have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
        have hBapos : ∀ x ∈ Ba', 1 ≤ x := fun x hx =>
          hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
        have hBbpos : ∀ x ∈ Bb', 1 ≤ x := fun x hx =>
          hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
        have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + Kb ∧
            (1 ∈ ((Ba'.sum + W - Ka) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
          right
          have hex2 : ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w := by
            by_contra hall
            push Not at hall
            have hle : ((Ba'.sum + W - Ka) ::ₘ Bb').sum ≤ ((Ba'.sum + W - Ka) ::ₘ Bb').card :=
              multiset_sum_le_card_of_le_one (fun x hx => by have := hall x hx; omega)
            rw [Multiset.sum_cons, Multiset.card_cons] at hle; omega
          rcases hex2 with ⟨w, hwB, hw2⟩
          refine ⟨w, hwB, hw2, by omega, Or.inl ?_⟩
          rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ w)]
          exact Multiset.mem_cons_of_mem h1Bb
        have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
          (W := W) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa (by omega) hC'ne
          hBapos hBbpos (fun y hy => by have := hCall3 y hy; omega)
          hlo hhi hsumB hKsum' (by omega) hsa hsb hTb_ok
        rwa [hBeq] at hres
      -- Prefix split of B2.toList at Ka (keeping 1 in Bb'!)
      let L := B2.toList
      have hL_coe : (L : Multiset ℕ) = B2 := Multiset.coe_toList B2
      have hL_sum : L.sum = d - 1 := by rw [← Multiset.sum_coe, hL_coe, hB2_sum]
      have hKa_lt : Ka < L.sum := by omega
      rcases list_prefix_split L (K := Ka) (by omega) hKa_lt with
        ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
      · have hPQ_B2 : (P : Multiset ℕ) + (Q : Multiset ℕ) = B2 := by rw [← hL_coe, hLPQ, Multiset.coe_add]
        have hP2 : ∀ x ∈ P, 2 ≤ x := fun x hx => hB2_ge2 x (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
        have hQ2 : ∀ y ∈ Q, 2 ≤ y := fun y hy => hB2_ge2 y (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
        have hP_2 : 2 * P.length ≤ P.sum := by
          have := list_length_mul_le_sum hP2; omega
        have hQ_2 : 2 * Q.length ≤ Q.sum := by
          have := list_length_mul_le_sum hQ2; omega
        have hQsum : Q.sum = d - 1 - Ka := by
          have := congrArg List.sum hLPQ; rw [List.sum_append, hL_sum, hPsum] at this; omega
        by_cases hne_const : ∃ x ∈ P, ∃ y ∈ Q, x ≠ y
        · rcases hne_const with ⟨x, hxP, y, hyQ, hxy⟩
          have hxle : x ≤ Ka := by
            have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
          have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
          have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · -- x < y: Ba' = P \ {x}, W = y, Bb' = 1 :: x :: (Q \ {y})
            let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
            let Bb' : Multiset ℕ := 1 ::ₘ x ::ₘ ((Q : Multiset ℕ).erase y)
            have hBeq : y ::ₘ (Ba' + Bb') = B := by
              rw [← hBeq1, ← hPQ_B2, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
                ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
              simp only [Ba', Bb', ← Multiset.singleton_add]; abel
            have hBa_sum : Ba'.sum = Ka - x := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
            have hBa_card : Ba'.card = P.length - 1 := by
              simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
            have hBb_card : Bb'.card = Q.length + 1 := by
              simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
              omega
            exact hclose_1Bb y Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
              (by have := hP2 x hxP; omega) (by omega) (by omega) (by omega)
          · -- y < x: Ba' = y :: (P \ {x}), W = x, Bb' = 1 :: (Q \ {y})
            let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
            let Bb' : Multiset ℕ := 1 ::ₘ ((Q : Multiset ℕ).erase y)
            have hBeq : x ::ₘ (Ba' + Bb') = B := by
              rw [← hBeq1, ← hPQ_B2, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
                ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
              simp only [Ba', Bb', ← Multiset.singleton_add]; abel
            have hBa_sum : Ba'.sum = Ka - x + y := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
              simp only [Ba', Multiset.sum_cons]; omega
            have hBa_card : Ba'.card = P.length := by
              simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
              omega
            have hBb_card : Bb'.card = Q.length := by
              simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
              omega
            have hP_extra : 2 * P.length + 1 ≤ P.sum := by
              have hx3 : 3 ≤ x := by have := hQ2 y hyQ; omega
              have hrest : 2 * (P.length - 1) ≤ ((P : Multiset ℕ).erase x).sum := by
                have h2s : ∀ z ∈ (P : Multiset ℕ).erase x, 2 ≤ z := fun z hz =>
                  hP2 z (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hz))
                have h1 := multiset_sum_ge_mul_card h2s
                have h2 := multiset_card_erase_eq (Multiset.mem_coe.mpr hxP)
                simp only [Multiset.coe_card] at h2; omega
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; omega
            exact hclose_1Bb x Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
              (by omega) (by have := hQ2 y hyQ; omega) (by omega) (by omega)
        · -- Constant B2 = replicate m w (w ≥ 2) and w ∣ Ka! Put 1 in Ba' so wb = 1!
          push Not at hne_const
          rcases List.exists_mem_of_ne_nil P hPne with ⟨w, hwP⟩
          rcases List.exists_mem_of_ne_nil Q hQne with ⟨q0, hq0Q⟩
          have hwq0 : w = q0 := hne_const w hwP q0 hq0Q
          have hB2_const : ∀ z ∈ B2, z = w := by
            intro z hz; rw [← hPQ_B2, Multiset.mem_add] at hz
            rcases hz with hzP | hzQ
            · exact (hne_const z (Multiset.mem_coe.mp hzP) q0 hq0Q).trans hwq0.symm
            · exact (hne_const w hwP z (Multiset.mem_coe.mp hzQ)).symm
          have hB2_rep : B2 = Multiset.replicate B2.card w := Multiset.eq_replicate.mpr ⟨rfl, hB2_const⟩
          have hw2 : 2 ≤ w := hB2_ge2 w (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hwP)))
          have hKa_eq : Ka = P.length * w := by
            have hP_rep : (P : Multiset ℕ) = Multiset.replicate P.length w :=
              Multiset.eq_replicate.mpr ⟨by simp, fun x hx => (hne_const x (Multiset.mem_coe.mp hx) q0 hq0Q).trans hwq0.symm⟩
            have := congrArg Multiset.sum hP_rep; simp [Multiset.sum_replicate, Multiset.sum_coe, hPsum] at this; omega
          have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
          have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
          have hwKa : w ≤ Ka := by rw [hKa_eq]; exact Nat.le_mul_of_pos_left w hPlen1
          have hKa_ge : P.length + 2 ≤ Ka := by
            by_cases hw3 : 3 ≤ w
            · have := Nat.mul_le_mul_left P.length hw3; omega
            · have hw_eq2 : w = 2 := by omega
              -- B ⊆ {1, 2}, so by hnot22 we have 3 ≤ K₁ ∧ 3 ≤ K₂, hence 3 ≤ Ka = 2 * P.length => 2 ≤ P.length!
              have hKa3 : 3 ≤ Ka := by
                rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨h13, h23⟩
                · rw [← hBeq1] at hbB
                  rcases Multiset.mem_cons.mp hbB with rfl | hbB2
                  · omega
                  · have := hB2_const b hbB2; omega
                · rcases hKa_in with rfl | rfl <;> omega
              omega
          -- Split W = w with Ba' = 1 :: replicate (P.length - 1) w (sum = Ka - w + 1 < Ka < Ka + 1) and Bb' = replicate Q.length w!
          let Ba' : Multiset ℕ := 1 ::ₘ Multiset.replicate (P.length - 1) w
          let Bb' : Multiset ℕ := Multiset.replicate Q.length w
          have hBeq : w ::ₘ (Ba' + Bb') = B := by
            have hPQlen : P.length + Q.length = B2.card := by
              have := congrArg List.length hLPQ; rw [List.length_append, ← Multiset.coe_card, hL_coe] at this; exact this.symm
            rw [← hBeq1, hB2_rep]
            dsimp [Ba', Bb']
            have h1 : w ::ₘ (1 ::ₘ Multiset.replicate (P.length - 1) w + Multiset.replicate Q.length w) =
                1 ::ₘ (w ::ₘ Multiset.replicate (P.length - 1 + Q.length) w) := by
              rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
            rw [h1]
            have hlen : B2.card = (P.length - 1 + Q.length) + 1 := by omega
            conv_rhs => rw [hlen, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
          have hBa_sum : Ba'.sum = Ka - w + 1 := by
            simp only [Ba', Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
            have hmul : (P.length - 1) * w + w = P.length * w := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hPlen1]
            omega
          have hBb_sum : Bb'.sum = d - 1 - Ka := by
            have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
          have hTb_ok : Bb' = 0 ∨ ∃ u ∈ (Ba'.sum + w - Ka) ::ₘ Bb', 2 ≤ u ∧ 5 ≤ u + Kb ∧
              (1 ∈ ((Ba'.sum + w - Ka) ::ₘ Bb').erase u ∨ 1 ∈ C') := by
            right
            have hwb1 : Ba'.sum + w - Ka = 1 := by omega
            rw [hwb1]
            refine ⟨w, Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩), hw2, by omega, Or.inl ?_⟩
            rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ w)]
            exact Multiset.mem_cons_self 1 _
          have hsumB : Ba'.sum + w + Bb'.sum = d := by omega
          have hcardB : Ba'.card + Bb'.card + C'.card + 2 = f := by
            have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
          have hBb_2 : 2 * Bb'.card ≤ Bb'.sum := by
            simp only [Bb', Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]
            have := Nat.mul_le_mul_left Q.length hw2; omega
          have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
            (W := w) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa (by omega) hC'ne
            (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hrep; omega; rw [Multiset.eq_of_mem_replicate hrep]; omega)
            (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
            (fun y hy => by have := hCall3 y hy; omega)
            (by omega) (by omega) hsumB hKsum' hcardB
            (by simp [Ba']; omega)
            (by omega)
            hTb_ok
          rwa [hBeq] at hres
      · -- Strict crossing L = P ++ W :: Q at Ka! Put 1 into Bb' = 1 :: Q!
        let Ba' : Multiset ℕ := (P : Multiset ℕ)
        let Bb' : Multiset ℕ := 1 ::ₘ (Q : Multiset ℕ)
        have hBeq : W ::ₘ (Ba' + Bb') = B := by
          rw [← hBeq1, ← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hP2 : 2 * P.length ≤ P.sum := by
          have h2 : ∀ x ∈ P, 2 ≤ x := fun x hx =>
            hB2_ge2 x (hL_coe ▸ Multiset.mem_coe.mpr (hLPQW ▸ List.mem_append_left _ hx))
          have := list_length_mul_le_sum h2; omega
        have hQ2 : 2 * Q.length ≤ Q.sum := by
          have h2 : ∀ y ∈ Q, 2 ≤ y := fun y hy =>
            hB2_ge2 y (hL_coe ▸ Multiset.mem_coe.mpr (hLPQW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
          have := list_length_mul_le_sum h2; omega
        have hsum_all := congrArg List.sum hLPQW
        rw [List.sum_append, List.sum_cons, hL_sum] at hsum_all
        exact hclose_1Bb W Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
          (by simp [Ba']; exact hlo) (by simp [Ba']; exact hhi)
          (by simp [Ba']; omega) (by simp [Bb']; omega)
    by_cases hK23 : 3 ≤ K₂
    · exact hsolve K₁ K₂ hK₁ hK23 hCsum (Or.inl rfl)
    · have hK13 : 3 ≤ K₁ := by omega
      exact hasTwoDarts_11_swap_K (hsolve K₂ K₁ hK₂ hK13 (by omega) (Or.inr rfl))

/-- **The Universal Two-Fixed-Point Multi-Tree Theorem**:
    Every genus-0 multi-tree `(f ::ₘ 1^{d-f}, B, K₁ ::ₘ K₂ ::ₘ C')` with `d ≥ f + 2`, `K₁, K₂ ≥ 2`,
    `B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C'`, satisfying the exact necessary conditions
    `(∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)` and `(K₁ = 2 ∧ K₂ = 2 → B.card = 1 ∨ 2 ≤ r₃(B) ∨ ∃ b ∈ B, 5 ≤ b)`
    admits `HasTwoDarts d (f ::ₘ 1^{d-f}) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂`. -/
private lemma universal_multiTree_twoFixedAt :
    ∀ (d : ℕ) {f K₁ K₂ : ℕ} {B C' : Multiset ℕ},
    2 ≤ f → f + 2 ≤ d → 2 ≤ K₁ → 2 ≤ K₂ →
    (∀ x ∈ B, 1 ≤ x) → (∀ y ∈ C', 1 ≤ y) →
    B.sum = d → K₁ + K₂ + C'.sum = d → B.card + C'.card + 1 = f →
    ((∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)) →
    (K₁ = 2 ∧ K₂ = 2 → B.card = 1 ∨ 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ b ∈ B, 5 ≤ b) →
    (B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C') →
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f K₁ K₂ B C' hf2 hfd hK₁ hK₂ hBpos hCpos hBsum hCsum hcard hnot22 h22ok hleaf
    have hr2_pos : 1 ≤ (B.filter (2 ≤ ·)).card := by
      by_contra h0
      have h0' : (B.filter (2 ≤ ·)).card = 0 := by omega
      have hle : B.sum ≤ B.card :=
        multiset_sum_le_card_of_le_one (fun x hx => by
          by_contra h2
          have : x ∈ B.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
          have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem this); omega)
      omega
    -- Case 0: r₂(B) = 1 (covers B.card = 1 as well!)
    by_cases hr1 : (B.filter (2 ≤ ·)).card = 1
    · exact twoFixed_of_r2_eq_one hf2 hfd hK₁ hK₂ hBpos hCpos hBsum hCsum hcard hr1 hleaf
    · have hr2 : 2 ≤ (B.filter (2 ≤ ·)).card := by omega
      have hBcard2 : 2 ≤ B.card := le_trans hr2 (Multiset.card_le_card (Multiset.filter_le _ _))
      have hleaf' : 1 ∈ B ∨ 1 ∈ C' := by
        rcases hleaf with h1 | h | h
        · omega
        · exact Or.inl h
        · exact Or.inr h
      -- Case 1: C' = 0
      by_cases hC'0 : C' = 0
      · subst hC'0
        have h1B : 1 ∈ B := by
          rcases hleaf' with h | h
          · exact h
          · simp at h
        exact twoFixed_star_base hf2 hfd hK₁ hK₂ hBpos hBsum (by simpa using hCsum) (by simpa using hcard) hr2 hnot22 h1B
      · have hC'card1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'0
        have hf3 : 3 ≤ f := by omega
        -- Case 2: 1 ∈ C'
        by_cases h1C : 1 ∈ C'
        · let Cr1 := C'.erase 1
          have hC'eq : 1 ::ₘ Cr1 = C' := Multiset.cons_erase h1C
          -- Subcase 2a: 2 ≤ C'.count 1 ∨ 1 ∈ B ∨ 2 ∈ B -> lift_opW!
          by_cases h2a : 2 ≤ C'.count 1 ∨ 1 ∈ B ∨ 2 ∈ B
          · -- Choose b ∈ B with 2 ≤ b: prefer 2 ∈ B, else any b ≥ 3 (pick b ≥ 5 when K₁ = K₂ = 2 and r₃ = 1).
            have hpick : ∃ b ∈ B, 2 ≤ b ∧
                ((∃ x ∈ (b - 1) ::ₘ B.erase b, 3 ≤ x) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)) ∧
                (K₁ = 2 ∧ K₂ = 2 → ((b - 1) ::ₘ B.erase b).card = 1 ∨
                  2 ≤ (((b - 1) ::ₘ B.erase b).filter (3 ≤ ·)).card ∨ ∃ x ∈ (b - 1) ::ₘ B.erase b, 5 ≤ x) ∧
                (1 ∈ (b - 1) ::ₘ B.erase b ∨ 1 ∈ Cr1) := by
              by_cases h2B : 2 ∈ B
              · refine ⟨2, h2B, le_refl 2, ?_, ?_, Or.inl (Multiset.mem_cons_self 1 _)⟩
                · rcases hnot22 with ⟨x, hxB, hx3⟩ | h33
                  · left; exact ⟨x, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr hxB), hx3⟩
                  · exact Or.inr h33
                · intro h22
                  rcases h22ok h22 with h1 | h3c | ⟨w, hwB, hw5⟩
                  · omega
                  · right; left
                    have hfilt : (((2 - 1) ::ₘ B.erase 2).filter (3 ≤ ·)) = B.filter (3 ≤ ·) := by
                      ext x; simp only [Multiset.count_filter]; split_ifs with h3
                      · rw [Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
                      · rfl
                    rw [hfilt]; exact h3c
                  · right; right
                    exact ⟨w, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr hwB), hw5⟩
              · -- 2 ∉ B, so every element ≥ 2 in B is ≥ 3! And 2 ≤ C'.count 1 ∨ 1 ∈ B!
                have h1_stay : ∀ b ∈ B, 2 ≤ b → 1 ∈ (b - 1) ::ₘ B.erase b ∨ 1 ∈ Cr1 := by
                  intro b _ hb2
                  rcases h2a with hc2 | h1B | h2B'
                  · right; exact Multiset.count_pos.mp (by rw [show Cr1 = C'.erase 1 from rfl, Multiset.count_erase_self]; omega)
                  · left; exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr h1B)
                  · exact absurd h2B' h2B
                have hr3_ge2 : 2 ≤ (B.filter (3 ≤ ·)).card := by
                  have hfeq : B.filter (2 ≤ ·) = B.filter (3 ≤ ·) := by
                    ext x; simp only [Multiset.count_filter]; split_ifs with h2 h3
                    · rfl
                    · have hx2 : x = 2 := by omega
                      subst hx2; exact Multiset.count_eq_zero.mpr h2B
                    · omega
                    · rfl
                  rw [← hfeq]; exact hr2
                -- Pick b ∈ B: if ∃ b ∈ B, 4 ≤ b, pick that b (keeps r₃ ≥ 2!). Else all ≥ 2 in B are = 3!
                by_cases hex4 : ∃ b ∈ B, 4 ≤ b
                · rcases hex4 with ⟨b, hbB, hb4⟩
                  refine ⟨b, hbB, by omega, Or.inl ⟨b - 1, Multiset.mem_cons_self _ _, by omega⟩, ?_, h1_stay b hbB (by omega)⟩
                  intro _
                  right; left
                  have hfeq : (((b - 1) ::ₘ B.erase b).filter (3 ≤ ·)).card = (B.filter (3 ≤ ·)).card := by
                    rw [Multiset.filter_cons_of_pos _ (by omega : 3 ≤ b - 1), Multiset.card_cons]
                    have hmem : b ∈ B.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hbB, by omega⟩
                    have h1 : (B.erase b).filter (3 ≤ ·) = (B.filter (3 ≤ ·)).erase b := by
                      ext x; simp only [Multiset.count_filter, multiset_count_erase]
                      split_ifs <;> omega
                    rw [h1, multiset_card_erase_eq hmem]; omega
                  omega
                · push Not at hex4
                  -- Every element >= 2 of B equals 3; if K1 = K2 = 2 then r3(B) >= 3
                  -- (since B = {3, 3, 1^k} forces |C'| <= 1, contradicting d = 6 + k >= 6 vs C.sum = 5).
                  have hr3_ge3_if22 : K₁ = 2 ∧ K₂ = 2 → 3 ≤ (B.filter (3 ≤ ·)).card := by
                    rintro ⟨rfl, rfl⟩
                    by_contra hlt3
                    have hr3_eq2 : (B.filter (3 ≤ ·)).card = 2 := by omega
                    have hfeq23 : B.filter (2 ≤ ·) = B.filter (3 ≤ ·) := by
                      ext x; simp only [Multiset.count_filter]; split_ifs with h2 h3
                      · rfl
                      · have hx2 : x = 2 := by omega
                        subst hx2; exact Multiset.count_eq_zero.mpr h2B
                      · omega
                      · rfl
                    have h1c : (B.filter (fun x => ¬ 2 ≤ x)).card = B.count 1 := by
                      rw [Multiset.count_eq_card_filter_eq]
                      congr 1
                      exact Multiset.filter_congr (fun x hx => by have := hBpos x hx; omega)
                    have hBsum_eq : B.sum = 6 + B.count 1 := by
                      have hsplit := Multiset.filter_add_not (2 ≤ ·) B
                      have hs := congrArg Multiset.sum hsplit
                      have h1_part : (B.filter (fun x => ¬ 2 ≤ x)) = Multiset.replicate (B.count 1) 1 := by
                        rw [Multiset.eq_replicate]
                        exact ⟨h1c, fun x hx => by have := Multiset.mem_filter.mp hx; have := hBpos x this.1; omega⟩
                      have h3_part : B.filter (2 ≤ ·) = Multiset.replicate 2 3 := by
                        rw [Multiset.eq_replicate]
                        exact ⟨by rw [hfeq23, hr3_eq2], fun x hx => by
                          have hxm := Multiset.mem_filter.mp hx
                          have hne2 : x ≠ 2 := fun h => h2B (h ▸ hxm.1)
                          have := hex4 x hxm.1; omega⟩
                      rw [h1_part, h3_part, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hs
                      simpa using hs.symm
                    have hBcard_eq : B.card = 2 + B.count 1 := by
                      have hsplit := Multiset.filter_add_not (2 ≤ ·) B
                      have hc := congrArg Multiset.card hsplit
                      rw [Multiset.card_add, h1c, hfeq23, hr3_eq2] at hc; omega
                    have hC1 : C'.card = 1 := by omega
                    rcases Multiset.card_eq_one.mp hC1 with ⟨z, rfl⟩
                    have hz1 : z = 1 := (Multiset.mem_singleton.mp h1C).symm
                    subst hz1; simp at hCsum; omega
                  have hne3 : B.filter (3 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
                  rcases Multiset.exists_mem_of_ne_zero hne3 with ⟨b, hb3m⟩
                  have hbB : b ∈ B := (Multiset.mem_filter.mp hb3m).1
                  have hb_eq3 : b = 3 := by have := (Multiset.mem_filter.mp hb3m).2; have := hex4 b hbB; omega
                  subst hb_eq3
                  have hother3 : ∃ x ∈ B.erase 3, 3 ≤ x := by
                    have hne2 : (B.filter (3 ≤ ·)).erase 3 ≠ 0 := by
                      have := multiset_card_erase_eq hb3m; exact Multiset.card_pos.mp (by omega)
                    rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨x, hx⟩
                    refine ⟨x, ?_, (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hx)).2⟩
                    have hle : (B.filter (3 ≤ ·)).erase 3 ≤ B.erase 3 := by
                      rw [Multiset.le_iff_count]; intro a
                      rw [multiset_count_erase, multiset_count_erase]
                      split_ifs
                      · exact Nat.sub_le_sub_right (Multiset.count_le_of_le 3 (Multiset.filter_le _ _)) 1
                      · exact Multiset.count_le_of_le a (Multiset.filter_le _ _)
                    exact Multiset.mem_of_le hle hx
                  rcases hother3 with ⟨x3, hx3, hx3_ge⟩
                  refine ⟨3, hbB, by omega, Or.inl ⟨x3, Multiset.mem_cons_of_mem hx3, hx3_ge⟩, ?_, h1_stay 3 hbB (by omega)⟩
                  intro h22
                  have h3c := hr3_ge3_if22 h22
                  right; left
                  rw [Multiset.filter_cons_of_neg _ (by omega : ¬ 3 ≤ 3 - 1)]
                  have h1 : (B.erase 3).filter (3 ≤ ·) = (B.filter (3 ≤ ·)).erase 3 := by
                    ext a; simp only [Multiset.count_filter, multiset_count_erase]
                    split_ifs <;> omega
                  rw [h1, multiset_card_erase_eq hb3m]; omega
            rcases hpick with ⟨b, hbB, hb2, hnot22', h22ok', hleaf_next⟩
            have hBeq : b ::ₘ B.erase b = B := Multiset.cons_erase hbB
            have hrec := ih (d - 1) (by omega) (f := f - 1) (K₁ := K₁) (K₂ := K₂)
              (B := (b - 1) ::ₘ B.erase b) (C' := Cr1)
              (by omega) (by omega) hK₁ hK₂
              (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBpos x (Multiset.mem_of_mem_erase hxb))
              (fun y hy => hCpos y (Multiset.mem_of_mem_erase hy))
              (by have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; rw [Multiset.sum_cons]; omega)
              (by have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega)
              (by dsimp only [Cr1]; rw [Multiset.card_cons, multiset_card_erase_eq hbB, multiset_card_erase_eq h1C]; omega)
              hnot22' h22ok' (Or.inr hleaf_next)
            have hlift := hasTwoDarts_11_lift_opW (by omega) (by omega) hrec
            have hd_eq : d - 1 + 1 = d := by omega
            have hf_eq : f - 1 + 1 = f := by omega
            have hrep_eq : d - 1 - (f - 1) = d - f := by omega
            have hb_eq : b - 1 + 1 = b := by omega
            rw [hf_eq, hrep_eq, hb_eq, hBeq] at hlift
            have hCz : K₁ ::ₘ K₂ ::ₘ 1 ::ₘ Cr1 = K₁ ::ₘ K₂ ::ₘ C' := by rw [hC'eq]
            rw [hCz] at hlift
            exact hasTwoDarts_cast hd_eq hlift
          · -- Subcase 2b: C'.count 1 = 1, 1 ∉ B, 2 ∉ B (all elements of B are ≥ 3!)
            push Not at h2a
            have hc1C : C'.count 1 = 1 := by
              have := Multiset.count_pos.mpr h1C; omega
            have hBall3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
              have hx1 := hBpos x hx
              have hne1 : x ≠ 1 := fun h => h2a.2.1 (h ▸ hx)
              have hne2 : x ≠ 2 := fun h => h2a.2.2 (h ▸ hx)
              omega
            exact twoFixed_case2b hf2 hfd hK₁ hK₂ hBall3 hCpos hBsum hCsum hcard hBcard2 h1C hc1C
        · -- Case 3: 1 ∉ C' and 1 ∈ B!
          have h1B : 1 ∈ B := by
            rcases hleaf' with h | h
            · exact h
            · exact absurd h h1C
          let Br1 := B.erase 1
          have hBeq1 : 1 ::ₘ Br1 = B := Multiset.cons_erase h1B
          -- Subcase 3a: 2 ≤ B.count 1 ∨ 2 ∈ C' -> lift_opB!
          by_cases h3a : 2 ≤ B.count 1 ∨ 2 ∈ C'
          · have hpickC : ∃ z ∈ C', 2 ≤ z ∧ (1 ∈ Br1 ∨ 1 ∈ (z - 1) ::ₘ C'.erase z) := by
              by_cases h2C : 2 ∈ C'
              · exact ⟨2, h2C, le_refl 2, Or.inr (Multiset.mem_cons_self 1 _)⟩
              · rcases Multiset.exists_mem_of_ne_zero hC'0 with ⟨z, hzC⟩
                have hzpos := hCpos z hzC
                have hzne1 : z ≠ 1 := fun h => h1C (h ▸ hzC)
                have h1Br1 : 1 ∈ Br1 := by
                  rcases h3a with hc2 | h2C'
                  · exact Multiset.count_pos.mp (by rw [show Br1 = B.erase 1 from rfl, Multiset.count_erase_self]; omega)
                  · exact absurd h2C' h2C
                exact ⟨z, hzC, by omega, Or.inl h1Br1⟩
            rcases hpickC with ⟨z, hzC, hz2, hleaf_next⟩
            have hCeq : z ::ₘ C'.erase z = C' := Multiset.cons_erase hzC
            have hBr1_not22 : (∃ b ∈ Br1, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂) := by
              rcases hnot22 with ⟨b, hbB, hb3⟩ | h33
              · exact Or.inl ⟨b, (Multiset.mem_erase_of_ne (by omega)).mpr hbB, hb3⟩
              · exact Or.inr h33
            have hBr1_22ok : K₁ = 2 ∧ K₂ = 2 → Br1.card = 1 ∨ 2 ≤ (Br1.filter (3 ≤ ·)).card ∨ ∃ b ∈ Br1, 5 ≤ b := by
              intro h22
              rcases h22ok h22 with h1 | h3c | ⟨b, hbB, hb5⟩
              · omega
              · right; left
                have hfeq : Br1.filter (3 ≤ ·) = B.filter (3 ≤ ·) := by
                  ext x; simp only [Multiset.count_filter]; split_ifs with h3
                  · rw [show Br1 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
                  · rfl
                rw [hfeq]; exact h3c
              · right; right; exact ⟨b, (Multiset.mem_erase_of_ne (by omega)).mpr hbB, hb5⟩
            have hrec := ih (d - 1) (by omega) (f := f - 1) (K₁ := K₁) (K₂ := K₂)
              (B := Br1) (C' := (z - 1) ::ₘ C'.erase z)
              (by omega) (by omega) hK₁ hK₂
              (fun x hx => hBpos x (Multiset.mem_of_mem_erase hx))
              (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hyc; omega; exact hCpos y (Multiset.mem_of_mem_erase hyc))
              (by have := congrArg Multiset.sum hBeq1; rw [Multiset.sum_cons, hBsum] at this; omega)
              (by have := congrArg Multiset.sum hCeq; rw [Multiset.sum_cons] at this; rw [Multiset.sum_cons]; omega)
              (by dsimp only [Br1]; rw [Multiset.card_cons, multiset_card_erase_eq h1B, multiset_card_erase_eq hzC]; omega)
              hBr1_not22 hBr1_22ok (Or.inr hleaf_next)
            have hlift := hasTwoDarts_11_lift_opB (by omega) (by omega) hrec
            have hd_eq : d - 1 + 1 = d := by omega
            have hf_eq : f - 1 + 1 = f := by omega
            have hrep_eq : d - 1 - (f - 1) = d - f := by omega
            have hz_eq : z - 1 + 1 = z := by omega
            rw [hf_eq, hrep_eq, hBeq1, hz_eq, hCeq] at hlift
            exact hasTwoDarts_cast hd_eq hlift
          · -- Subcase 3b: B.count 1 = 1, 1 ∉ C', 2 ∉ C' (all elements of C' are ≥ 3!)
            push Not at h3a
            have hc1B : B.count 1 = 1 := by have := Multiset.count_pos.mpr h1B; omega
            have hCall3 : ∀ y ∈ C', 3 ≤ y := fun y hy => by
              have hy1 := hCpos y hy
              have hne1 : y ≠ 1 := fun h => h1C (h ▸ hy)
              have hne2 : y ≠ 2 := fun h => h3a.2 (h ▸ hy)
              omega
            have h22ok' : K₁ = 2 ∧ K₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w := fun h22 => by
              rcases h22ok h22 with h1 | h3 | h5
              · omega
              · exact Or.inl h3
              · exact Or.inr h5
            exact twoFixed_case3b hf2 hfd hK₁ hK₂ hBpos hCall3 hBsum hCsum hcard hr2 hC'0 hnot22 h22ok' h1B hc1B

/-! ### Section 4: Unified 3-Mode Orthogonal BowTie Realizability (`ortho_bowtie_realizable`) -/

/-- Unified piece builder for `OrthoBowTie`: constructs either `(f, 1)` (`e = 0`) via `hasTwoDarts_r1_f_1`
    or `(1, 1)` (`e = 1`) via `universal_multiTree_twoFixedAt`. -/
private lemma bowtie_build_piece {d f k₁ k₂ e : ℕ} {B C' : Multiset ℕ}
    (he : e ≤ 1) (hf2 : 2 ≤ f) (hfd : f + 1 + e ≤ d) (hk₁ : 1 + e ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : k₁ + k₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hok : B.card = 1 ∨ (1 ∈ B ∨ 1 ∈ C' ∨ e = 0 ∧ k₁ = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ B, 2 ≤ w ∧ 5 ≤ w + k₂
      else ((∃ w ∈ B, 3 ≤ w) ∨ 3 ≤ k₁ ∧ 3 ≤ k₂) ∧
        (k₁ = 2 ∧ k₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w)) :
    HasTwoDarts d
      ((if e = 0 then f else 1) ::ₘ 1 ::ₘ
        ((if e = 0 then (0 : Multiset ℕ) else {f}) + Multiset.replicate (d - f - 1 - e) 1))
      B (k₁ ::ₘ k₂ ::ₘ C') (if e = 0 then f else 1) 1 k₁ k₂ := by
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte, zero_add, Nat.sub_zero]
    have hrep_eq : d - f - 1 = d - 1 - f := by omega
    rw [hrep_eq]
    rcases hok with hB1 | ⟨hleaf, hf3, w, hwB, hw2, hwk2⟩
    · -- B.card = 1 (B = {d}): star on B!
      rcases Multiset.card_eq_one.mp hB1 with ⟨w, rfl⟩
      rw [Multiset.sum_singleton] at hBsum; subst w
      have hd3 : 3 ≤ d := by omega
      have hpos0 : ∀ y ∈ ((k₂ - 1) ::ₘ k₁ ::ₘ C'), 0 < y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy1
        · omega
        · rcases Multiset.mem_cons.mp hy1 with rfl | hyc
          · omega
          · exact hCpos y hyc
      have hgcd_le : ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd *
          (({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1) ≤ d - 1 := by
        have hc : ({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = ((k₂ - 1) ::ₘ k₁ ::ₘ C').card := by simp
        rw [hc]
        have hg : ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd := by
          have hgpos : 0 < ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd := by
            by_contra h0
            have hg0 : ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd = 0 := by omega
            have := Multiset.gcd_dvd (s := (k₂ - 1) ::ₘ k₁ ::ₘ C') (Multiset.mem_cons_self (k₂ - 1) (k₁ ::ₘ C'))
            rw [hg0, zero_dvd_iff] at this; omega
          exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
        calc ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd * ((k₂ - 1) ::ₘ k₁ ::ₘ C').card
            ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd * ((k₂ - 1) ::ₘ k₁ ::ₘ C').card := Nat.mul_le_mul_right _ hg
          _ ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').sum := multiset_gcd_mul_card_le_sum _ hpos0
          _ = d - 1 := by simp; omega
      have hmt : HasMultiTree (d - 1) {d - 1} ((k₂ - 1) ::ₘ k₁ ::ₘ C') :=
        universal_multiTree (1 + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card) (by simp)
          (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
          (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega) hpos0
          (Multiset.sum_singleton _) (by simp; omega) hgcd_le
      rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
      rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self (k₂ - 1) _) with ⟨u, hzu⟩
      have hyu : oL y u = d - 1 := oL_eq_of_fullCycleType_singleton hfy u
      have hcf : ({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = f := by
        simp only [Multiset.card_singleton, Multiset.card_cons] at hcard ⊢; clear * - hcard; omega
      rw [hcf] at hfx
      have hedge : HasEdgeAt (d - 1) (f ::ₘ Multiset.replicate (d - 1 - f) 1)
          ((d - 1) ::ₘ 0) ((k₂ - 1) ::ₘ k₁ ::ₘ C') (d - 1) (k₂ - 1) :=
        ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
      exact hasTwoDarts_r1_f_1 hf2 (by clear * - hfd; omega) (by clear * - hd3; omega) hk₂ hedge
    · -- B.card ≥ 2, f ≥ 3: universal_multiTree_edgeAt!
      have hBeq : w ::ₘ B.erase w = B := Multiset.cons_erase hwB
      have hBcard1 : 1 ≤ B.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hwB)
      have hleaf' : 1 ∈ B.erase w ∨ 1 ∈ k₁ ::ₘ C' := by
        rcases hleaf with h1B | h1C | ⟨_, rfl⟩
        · exact Or.inl ((Multiset.mem_erase_of_ne (by omega)).mpr h1B)
        · exact Or.inr (Multiset.mem_cons_of_mem h1C)
        · exact Or.inr (Multiset.mem_cons_self 1 C')
      have hmte := universal_multiTree_edgeAt (d - 1) (w := w - 1) (v := k₂ - 1)
        (b_rem := B.erase w) (c_rem := k₁ ::ₘ C')
        (by rw [multiset_card_erase_eq hwB, Multiset.card_cons]; clear * - hcard hf3 hBcard1; omega)
        (by clear * - hw2; omega) (by clear * - hk₂; omega) (by clear * - hwk2 hw2 hk₂; omega)
        (fun x hx => hBpos x (Multiset.mem_of_mem_erase hx))
        (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hyc; (clear * - hk₁; omega); exact hCpos y hyc)
        (by have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; clear * - this hw2; omega)
        (by simp; clear * - hCsum hk₂; omega)
        (by rw [multiset_card_erase_eq hwB, Multiset.card_cons]; clear * - hcard hfd hBcard1; omega)
        hleaf'
      have hedge := hasEdgeAt_of_multiTreeEdgeAt hmte
      have hcf : ((w - 1) ::ₘ B.erase w).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = f := by
        simp only [Multiset.card_cons, multiset_card_erase_eq hwB]; clear * - hcard hBcard1; omega
      rw [hcf] at hedge
      rw [← hBeq]
      exact hasTwoDarts_r1_f_1 hf2 (by clear * - hfd; omega) hw2 hk₂ hedge
  · have he1 : e = 1 := by omega
    subst he1
    simp only [one_ne_zero, ↓reduceIte]
    have hnot22 : (∃ w ∈ B, 3 ≤ w) ∨ (3 ≤ k₁ ∧ 3 ≤ k₂) := by
      rcases hok with hB1 | ⟨_, h1, _⟩
      · rcases Multiset.card_eq_one.mp hB1 with ⟨w, rfl⟩
        rw [Multiset.sum_singleton] at hBsum
        exact Or.inl ⟨w, Multiset.mem_singleton_self w, by omega⟩
      · exact h1
    have h22ok : k₁ = 2 ∧ k₂ = 2 → B.card = 1 ∨ 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w := by
      intro h22
      rcases hok with hB1 | ⟨_, _, h2⟩
      · exact Or.inl hB1
      · exact Or.inr (h2 h22)
    have hleaf : B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C' := by
      rcases hok with hB1 | ⟨hL, _, _⟩
      · exact Or.inl hB1
      · rcases hL with h1 | h2 | ⟨h0, _⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · omega
    have ht := universal_multiTree_twoFixedAt d (f := f) (K₁ := k₁) (K₂ := k₂) (B := B) (C' := C')
      hf2 (by omega) (by omega) hk₂ hBpos hCpos hBsum hCsum hcard hnot22 h22ok hleaf
    have hax : f ::ₘ Multiset.replicate (d - f) 1 =
        1 ::ₘ 1 ::ₘ ({f} + Multiset.replicate (d - f - 1 - 1) 1) := by
      have hrep : d - f = (d - f - 1 - 1) + 2 := by clear * - hfd; omega
      have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
      conv_lhs => rw [hrep, Multiset.replicate_add, h2r]
      simp only [← Multiset.singleton_add, add_zero]; ac_rfl
    rwa [hax] at ht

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

/-- Parallel BowTie (`e₁ = 0, e₂ = 1`) for `h = 1, r₂(A) = 3, 2 ∈ A`:
    directly glues `bowtie_build_piece (e = 0)` and `bowtie_build_piece (e = 1)` via `bowtie_glue`. -/
private lemma par_bowtie_r3_realizable {d f₁ f₂ s₁ s₂ k₁ k₂ l₁ l₂ : ℕ}
    {B₁ B₂ C₁' C₂' : Multiset ℕ}
    (hf₁ : 3 ≤ f₁) (hf₂ : 2 ≤ f₂) (hs₁ : 1 ≤ s₁) (hs₂ : 2 ≤ s₂)
    (hk₁ : 1 ≤ k₁) (hk₂ : 2 ≤ k₂) (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₁p : ∀ y ∈ C₁', 1 ≤ y) (hC₂p : ∀ y ∈ C₂', 1 ≤ y)
    (hd₁ : f₁ + s₁ = B₁.sum) (hC₁s : k₁ + k₂ + C₁'.sum = B₁.sum)
    (hcard₁ : B₁.card + C₁'.card + 1 = f₁)
    (hd₂ : f₂ + s₂ = B₂.sum) (hC₂s : l₁ + l₂ + C₂'.sum = B₂.sum)
    (hcard₂ : B₂.card + C₂'.card + 1 = f₂)
    (hd : B₁.sum + B₂.sum = d)
    (hok₁ : B₁.card = 1 ∨ (1 ∈ B₁ ∨ 1 ∈ C₁' ∨ k₁ = 1) ∧ ∃ w ∈ B₁, 2 ≤ w ∧ 5 ≤ w + k₂)
    (hok₂ : B₂.card = 1 ∨ (1 ∈ B₂ ∨ 1 ∈ C₂') ∧
      ((∃ w ∈ B₂, 3 ≤ w) ∨ 3 ≤ l₁ ∧ 3 ≤ l₂) ∧
      (l₁ = 2 ∧ l₂ = 2 → 2 ≤ (B₂.filter (3 ≤ ·)).card ∨ ∃ w ∈ B₂, 5 ≤ w)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (f₁ + 1) ::ₘ 2 ::ₘ f₂ ::ₘ Multiset.replicate (s₁ + s₂ - 3) 1 ∧
      fullCycleType y = B₁ + B₂ ∧
      fullCycleType z = (k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp₁ := bowtie_build_piece (d := B₁.sum) (f := f₁) (k₁ := k₁) (k₂ := k₂) (e := 0)
    (by omega) (by omega) (by omega) (by omega) hk₂ hB₁p hC₁p rfl hC₁s hcard₁
    (hok₁.imp id (fun ⟨h1, hw⟩ => ⟨by rcases h1 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨rfl, h⟩), by simp [hf₁, hw]⟩))
  have hp₂ := bowtie_build_piece (d := B₂.sum) (f := f₂) (k₁ := l₁) (k₂ := l₂) (e := 1)
    (by omega) hf₂ (by omega) (by omega) hl₂ hB₂p hC₂p rfl hC₂s hcard₂
    (hok₂.imp id (fun ⟨h1, h2⟩ => ⟨by rcases h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
      by simp only [one_ne_zero, ↓reduceIte]; exact h2⟩))
  simp only [↓reduceIte, zero_add, Nat.sub_zero, one_ne_zero] at hp₁ hp₂
  rcases bowtie_glue hp₁ hp₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  subst hd
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx]
  have hrep : (B₁.sum - f₁ - 1) + (B₂.sum - f₂ - 1 - 1) = s₁ + s₂ - 3 := by omega
  rw [show (1 + 1 : ℕ) = 2 from rfl]
  calc (f₁ + 1) ::ₘ 2 ::ₘ (Multiset.replicate (B₁.sum - f₁ - 1) 1 +
        ({f₂} + Multiset.replicate (B₂.sum - f₂ - 1 - 1) 1))
      = (f₁ + 1) ::ₘ 2 ::ₘ f₂ ::ₘ (Multiset.replicate (B₁.sum - f₁ - 1) 1 +
          Multiset.replicate (B₂.sum - f₂ - 1 - 1) 1) := by
        simp only [← Multiset.singleton_add]; abel
    _ = (f₁ + 1) ::ₘ 2 ::ₘ f₂ ::ₘ Multiset.replicate (s₁ + s₂ - 3) 1 := by
        rw [← Multiset.replicate_add, hrep]

-- ============================================================================
-- High-Level Gluing Wrappers: Chain2Hub, Triangle3Tree, 2Cycle+Tail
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

-- ============================================================================
-- Section 1: H1 (min r₂ = 3, 2 ∈ A) Core Analytic Engines
--   1. Multiset & sorted-list decomposition helpers
--   2. Engine 1: `h1_r2_gc_master` (1-call `h2_gc_shift` + `chain2hub_glue`)
--   3. Engine 2: `h1_r2_q3_zero_ivt` (zero-IVT solver for `q = 3`)
--   4. Engine 3: `h1_r2_const1_1d_ivt` (1D `discrete_ivt_sorted` for `const + 1`)
-- ============================================================================

/-- Sort a multiset of natural numbers into an ascending `List ℕ` with the same multiset,
    length, sum, and membership. -/
private lemma exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) := by
  refine ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

/-- Extract the top two elements `W₁ ≥ W₂ ≥ 3` from any `Branch d B` with `r₃(B) ≥ 2`,
    splitting the remainder into `1`s and a sorted `≥ 2` list `Lb` bounded above by `W₂`. -/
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

/-- Decompose `A` with `Branch d A`, `r₂(A) = 3`, `r₃(A) ≥ 2`, `2 ∈ A` into
    `A = p ::ₘ q ::ₘ 2 ::ₘ replicate sA 1` with `3 ≤ q ≤ p` and `p + q + 2 + sA = d`. -/
private lemma decomp_r2_eq3_2in {d : ℕ} {A : Multiset ℕ}
    (hA : Branch d A) (hr2 : (A.filter (2 ≤ ·)).card = 3)
    (hr3 : 2 ≤ (A.filter (3 ≤ ·)).card) (h2in : 2 ∈ A) :
    ∃ (p q sA : ℕ), 3 ≤ q ∧ q ≤ p ∧
      A = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      p + q + 2 + sA = d ∧ A.count 1 = sA := by
  rcases extract_top2_ge3 hA hr3 with ⟨p, q, sA, La, hq3, hqp, hA_eq, _, hLa_p, hcnt⟩
  have h2_in_A2 : 2 ∈ (p ::ₘ q ::ₘ (La : Multiset ℕ)) := by
    have : 2 ∈ p ::ₘ q ::ₘ ((La : Multiset ℕ) + Multiset.replicate sA 1) := by rwa [← hA_eq]
    simp only [Multiset.mem_cons, Multiset.mem_add] at this ⊢
    rcases this with rfl | rfl | hLa | hrep
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hLa)
    · exfalso; have := Multiset.eq_of_mem_replicate hrep; omega
  have hLa_len : La.length = 1 := by
    have hf : A.filter (2 ≤ ·) = p ::ₘ q ::ₘ (La : Multiset ℕ) := by
      rw [hA_eq, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_add]
      have hLa_f : (La : Multiset ℕ).filter (2 ≤ ·) = (La : Multiset ℕ) :=
        Multiset.filter_eq_self.mpr (fun x hx => (hLa_p x (Multiset.mem_coe.mp hx)).1)
      have hrep_f : (Multiset.replicate sA 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx => by have := Multiset.eq_of_mem_replicate hx; omega)
      rw [hLa_f, hrep_f, add_zero]
    rw [hf, Multiset.card_cons, Multiset.card_cons, Multiset.coe_card] at hr2
    omega
  rcases List.length_eq_one_iff.mp hLa_len with ⟨r, rfl⟩
  have hr2_eq : r = 2 := by
    simp only [Multiset.mem_cons, Multiset.mem_coe, List.mem_singleton] at h2_in_A2
    omega
  subst hr2_eq
  refine ⟨p, q, sA, hq3, hqp, ?_, ?_, hcnt⟩
  · rw [hA_eq]; simp only [Multiset.coe_singleton, Multiset.singleton_add]
  · have hs := hA.2.1
    rw [hA_eq] at hs
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.coe_singleton, Multiset.sum_singleton,
      Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega

/-- In a sorted `≥ 2` list `L` containing an element `≥ 3`, every non-empty `maxSum` gains `+1`:
    `2 * k + 1 ≤ maxSum L k` for all `1 ≤ k ≤ L.length`. -/
private lemma maxSum_ge_two_mul_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) (h3 : ∃ x ∈ L, 3 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    2 * k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by rcases h3 with ⟨x, hx, _⟩; exact List.ne_nil_of_mem hx
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlast3 : 3 ≤ L[L.length - 1]'(by omega) := by
    rcases h3 with ⟨x, hx, hx3⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    by_cases hlast : i = L.length - 1
    · subst hlast; exact hx3
    · have hle := List.pairwise_iff_getElem.mp hsort i (L.length - 1) hi (by omega) (by omega)
      omega
  have hdrop : L.drop (L.length - k) = (L.drop (L.length - k)).dropLast ++
      [L[L.length - 1]'(by omega)] := by
    set D := L.drop (L.length - k)
    have hD_len : D.length = k := by simp [D]; omega
    have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : D.getLast hD_ne = L[L.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      have : D[D.length - 1]'(by omega) = L[L.length - k + (D.length - 1)]'(by omega) :=
        List.getElem_drop
      rw [this]; congr 1; omega
    rw [← hlast_eq]; exact (List.dropLast_append_getLast hD_ne).symm
  have hdl_len : (L.drop (L.length - k)).dropLast.length = k - 1 := by
    rw [List.length_dropLast, List.length_drop]; omega
  have hdl_ge2 : ∀ x ∈ (L.drop (L.length - k)).dropLast, 2 ≤ x := fun x hx =>
    h2 x (List.mem_of_mem_drop (List.dropLast_subset _ hx))
  have hdl_sum : 2 * (k - 1) ≤ ((L.drop (L.length - k)).dropLast).sum := by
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

/-- General step bound for `h2_gc_shift` with arbitrary `sb, sc` (identical to `h2_c1_step`
    without the `sb + sc = 1` restriction). -/
private lemma h1_gc_step_of_sp2 {Lb Lc : List ℕ} {w v sb sc d_lo d_hi d2 : ℕ}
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

/-- Pure `≥ 2` upper bound on `gcMinK`: for any sorted `≥ 2` list `L` with `3 ≤ w`,
    `t ≤ L.sum + (w - 1)`, setting `e = 1` if `∃ x ∈ L, 3 ≤ x` else `0`:
    - `gcMinK L w t = 0` if `t ≤ w - 1`;
    - `2 * gcMinK L w t ≤ t - w + 2` always when `1 ≤ gcMinK L w t`;
    - `2 * gcMinK L w t ≤ t - w + 2 - e` when `2 ≤ gcMinK L w t`;
    - strictness: if `2 * gcMinK L w t = t - w + 2 - e` and `t = maxSum L (gcMinK L w t) + (w - 1)`
      then `gcMinK` is tight. -/
private lemma h1_gcMinK_ge2_bound {L : List ℕ} {w t : ℕ}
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

/-- Reusable builder for the middle two-edge genus-0 tree `M₁` in `Chain2Hub` constructions,
    handling `1 ∈ B₁' ∨ 1 ∈ C₁'` via `universal_multiTree_twoEdges` and the boundary cases
    `(w₁', v₁') ∈ {(1, 2), (2, 1)}` via `twoEdges_f3` (when `B₁' = C₁' = 0`) or
    `twoEdges_of_w1_eq_one` / `twoEdges_of_v1_eq_one` + `universal_multiTree_edgeAt`. -/
private lemma h1_build_M1_twoEdges {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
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

/-- Left-endpoint inequality `gcMinK Lb W₁ q + gcMinK Lc V₁ q ≤ q - 3` for `h1_r2_gc_alg`. -/
private lemma h1_r2_gc_alg_lo_le {Lb Lc : List ℕ} {q W₁ V₁ : ℕ}
    (hq4 : 4 ≤ q) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hqb : q ≤ Lb.sum + (W₁ - 1)) (hqc : q ≤ Lc.sum + (V₁ - 1))
    (hq4_ok : q = 4 → 5 ≤ W₁ ∨ 5 ≤ V₁)
    (hWV_eb : 9 ≤ W₁ + V₁ + (if ∃ x ∈ Lb, 3 ≤ x then 1 else 0) + (if ∃ y ∈ Lc, 3 ≤ y then 1 else 0))
    (hq45_ok : (q = 4 ∨ q = 5) →
      ¬ (W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2) ∧
      ¬ (V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb, x ≤ 2)) :
    gcMinK Lb W₁ q + gcMinK Lc V₁ q ≤ q - 3 := by
  classical
  set eb := if ∃ x ∈ Lb, 3 ≤ x then 1 else 0
  set ec := if ∃ y ∈ Lc, 3 ≤ y then 1 else 0
  have hWV_eb' : 9 ≤ W₁ + V₁ + eb + ec := hWV_eb
  have heb_le : eb ≤ 1 := by simp only [eb]; split_ifs <;> decide
  have hec_le : ec ≤ 1 := by simp only [ec]; split_ifs <;> decide
  have heb_ex : eb = 1 ↔ ∃ x ∈ Lb, 3 ≤ x := by simp only [eb]; split_ifs <;> simp_all
  have hec_ex : ec = 1 ↔ ∃ y ∈ Lc, 3 ≤ y := by simp only [ec]; split_ifs <;> simp_all
  have heb0_all : eb = 0 → ∀ x ∈ Lb, x ≤ 2 := fun h x hx => by
    by_contra hgt; exact absurd (heb_ex.mpr ⟨x, hx, by omega⟩) (by omega)
  have hec0_all : ec = 0 → ∀ y ∈ Lc, y ≤ 2 := fun h y hy => by
    by_contra hgt; exact absurd (hec_ex.mpr ⟨y, hy, by omega⟩) (by omega)
  set kb := gcMinK Lb W₁ q
  set kc := gcMinK Lc V₁ q
  have hbd_b : (kb = 0 → q ≤ W₁ - 1) ∧ (1 ≤ kb → 2 * kb + W₁ ≤ q + 2) ∧
      (2 ≤ kb → (∃ x ∈ Lb, 3 ≤ x) → 2 * kb + W₁ + 1 ≤ q + 2) :=
    h1_gcMinK_ge2_bound hsb hb2 hW3 hqb
  have hbd_c : (kc = 0 → q ≤ V₁ - 1) ∧ (1 ≤ kc → 2 * kc + V₁ ≤ q + 2) ∧
      (2 ≤ kc → (∃ y ∈ Lc, 3 ≤ y) → 2 * kc + V₁ + 1 ≤ q + 2) :=
    h1_gcMinK_ge2_bound hsc hc2 hV3 hqc
  have hge2_b : 2 ≤ kb → 2 * kb + W₁ + eb ≤ q + 2 := fun hk2 => by
    by_cases heb1 : eb = 1
    · have := hbd_b.2.2 hk2 (heb_ex.mp heb1); clear * - heb1 this; omega
    · have := hbd_b.2.1 (by clear * - hk2; omega); clear * - heb1 heb_le this; omega
  have hge2_c : 2 ≤ kc → 2 * kc + V₁ + ec ≤ q + 2 := fun hk2 => by
    by_cases hec1 : ec = 1
    · have := hbd_c.2.2 hk2 (hec_ex.mp hec1); clear * - hec1 this; omega
    · have := hbd_c.2.1 (by clear * - hk2; omega); clear * - hec1 hec_le this; omega
  have hkb_tri : kb = 0 ∨ kb = 1 ∨ 2 ≤ kb := by clear * -; omega
  have hkc_tri : kc = 0 ∨ kc = 1 ∨ 2 ≤ kc := by clear * -; omega
  rcases hkb_tri with hb0 | hb1 | hb2' <;> rcases hkc_tri with hc0 | hc1 | hc2'
  · clear * - hb0 hc0 hq4; omega
  · clear * - hb0 hc1 hq4; omega
  · have h2 := hbd_c.2.1 (by clear * - hc2'; omega)
    clear * - hb0 hc2' h2 hV3 hq4; omega
  · clear * - hb1 hc0 hq4; omega
  · have h1 := hbd_b.2.1 (by clear * - hb1; omega)
    have h2 := hbd_c.2.1 (by clear * - hc1; omega)
    by_cases hq4e : q = 4
    · have h5 := hq4_ok hq4e; clear * - hb1 hc1 h1 h2 hq4e h5; omega
    · clear * - hb1 hc1 hq4 hq4e; omega
  · have h1 := hbd_b.2.1 (by clear * - hb1; omega)
    have h2 := hge2_c hc2'
    by_cases hq5e : q = 5
    · exfalso
      have hV3e : V₁ = 3 := by clear * - hc2' h2 hV3 hq5e; omega
      have hec0 : ec = 0 := by clear * - hc2' h2 hV3e hq5e; omega
      have hW5e : W₁ = 5 := by clear * - hb1 h1 hV3e hec0 heb_le hWV_eb' hq5e; omega
      exact (hq45_ok (Or.inr hq5e)).1 ⟨hW5e, hV3e, hec0_all hec0⟩
    · clear * - hb1 hc2' h2 hV3 hq4 hq5e; omega
  · have h1 := hbd_b.2.1 (by clear * - hb2'; omega)
    clear * - hb2' hc0 h1 hW3 hq4; omega
  · have h2 := hbd_c.2.1 (by clear * - hc1; omega)
    have h1 := hge2_b hb2'
    by_cases hq5e : q = 5
    · exfalso
      have hW3e : W₁ = 3 := by clear * - hb2' h1 hW3 hq5e; omega
      have heb0 : eb = 0 := by clear * - hb2' h1 hW3e hq5e; omega
      have hV5e : V₁ = 5 := by clear * - hc1 h2 hW3e heb0 hec_le hWV_eb' hq5e; omega
      exact (hq45_ok (Or.inr hq5e)).2 ⟨hV5e, hW3e, heb0_all heb0⟩
    · clear * - hb2' hc1 h1 hW3 hq4 hq5e; omega
  · have h1 := hge2_b hb2'
    have h2 := hge2_c hc2'
    clear * - h1 h2 hWV_eb' hq4; omega

/-- Left-endpoint strictness for `h1_r2_gc_alg`. -/
private lemma h1_r2_gc_alg_lo_strict {Lb Lc : List ℕ} {q W₁ V₁ : ℕ}
    (hq4 : 4 ≤ q) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hqb : q ≤ Lb.sum + (W₁ - 1)) (hqc : q ≤ Lc.sum + (V₁ - 1))
    (hWV_eb : 9 ≤ W₁ + V₁ + (if ∃ x ∈ Lb, 3 ≤ x then 1 else 0) + (if ∃ y ∈ Lc, 3 ≤ y then 1 else 0))
    (hq45_ok : (q = 4 ∨ q = 5) →
      ¬ (W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2) ∧
      ¬ (V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (heq : gcMinK Lb W₁ q + gcMinK Lc V₁ q = q - 3) :
    q < maxSum Lb (gcMinK Lb W₁ q) + (W₁ - 1) ∨
    q < maxSum Lc (gcMinK Lc V₁ q) + (V₁ - 1) := by
  classical
  set eb := if ∃ x ∈ Lb, 3 ≤ x then 1 else 0
  set ec := if ∃ y ∈ Lc, 3 ≤ y then 1 else 0
  have hWV_eb' : 9 ≤ W₁ + V₁ + eb + ec := hWV_eb
  have heb_le : eb ≤ 1 := by simp only [eb]; split_ifs <;> decide
  have hec_le : ec ≤ 1 := by simp only [ec]; split_ifs <;> decide
  have heb_ex : eb = 1 ↔ ∃ x ∈ Lb, 3 ≤ x := by simp only [eb]; split_ifs <;> simp_all
  have hec_ex : ec = 1 ↔ ∃ y ∈ Lc, 3 ≤ y := by simp only [ec]; split_ifs <;> simp_all
  have heb0_all : eb = 0 → ∀ x ∈ Lb, x ≤ 2 := fun h x hx => by
    by_contra hgt; exact absurd (heb_ex.mpr ⟨x, hx, by omega⟩) (by omega)
  have hec0_all : ec = 0 → ∀ y ∈ Lc, y ≤ 2 := fun h y hy => by
    by_contra hgt; exact absurd (hec_ex.mpr ⟨y, hy, by omega⟩) (by omega)
  set kb := gcMinK Lb W₁ q
  set kc := gcMinK Lc V₁ q
  have hsp_b : kb ≤ Lb.length ∧ q ≤ maxSum Lb kb + (W₁ - 1) ∧
      ∀ k < kb, maxSum Lb k + (W₁ - 1) < q := gcMinK_spec hqb
  have hsp_c : kc ≤ Lc.length ∧ q ≤ maxSum Lc kc + (V₁ - 1) ∧
      ∀ k < kc, maxSum Lc k + (V₁ - 1) < q := gcMinK_spec hqc
  by_contra hno
  have hbeq : maxSum Lb kb + (W₁ - 1) = q := by
    have hle := hsp_b.2.1
    by_contra hne; exact hno (Or.inl (by clear * - hle hne; omega))
  have hceq : maxSum Lc kc + (V₁ - 1) = q := by
    have hle := hsp_c.2.1
    by_contra hne; exact hno (Or.inr (by clear * - hle hne; omega))
  have hms_b : 1 ≤ kb → 2 * kb + eb ≤ maxSum Lb kb := fun hk1 => by
    by_cases heb1 : eb = 1
    · have := maxSum_ge_two_mul_add_one hsb hb2 (heb_ex.mp heb1) hk1 hsp_b.1
      clear * - heb1 this; omega
    · have := maxSum_ge_two_mul hb2 hsp_b.1
      clear * - heb1 heb_le this; omega
  have hms_c : 1 ≤ kc → 2 * kc + ec ≤ maxSum Lc kc := fun hk1 => by
    by_cases hec1 : ec = 1
    · have := maxSum_ge_two_mul_add_one hsc hc2 (hec_ex.mp hec1) hk1 hsp_c.1
      clear * - hec1 this; omega
    · have := maxSum_ge_two_mul hc2 hsp_c.1
      clear * - hec1 hec_le this; omega
  by_cases hb0 : kb = 0
  · have h0 : maxSum Lb 0 = 0 := by simp [maxSum]
    rw [hb0, h0, zero_add] at hbeq
    have hc1 : 1 ≤ kc := by clear * - hb0 heq hq4; omega
    have h2 := hms_c hc1
    have hq4e : q = 4 := by clear * - hb0 heq h2 hceq hV3 hq4; omega
    have hW5e : W₁ = 5 := by clear * - hbeq hq4e hW3; omega
    have hV3e : V₁ = 3 := by clear * - hb0 heq h2 hceq hV3 hq4e; omega
    have hec0 : ec = 0 := by clear * - hb0 heq h2 hceq hV3e hq4e; omega
    exact (hq45_ok (Or.inl hq4e)).1 ⟨hW5e, hV3e, hec0_all hec0⟩
  · by_cases hc0 : kc = 0
    · have h0 : maxSum Lc 0 = 0 := by simp [maxSum]
      rw [hc0, h0, zero_add] at hceq
      have hb1 : 1 ≤ kb := by clear * - hc0 heq hq4; omega
      have h1 := hms_b hb1
      have hq4e : q = 4 := by clear * - hc0 heq h1 hbeq hW3 hq4; omega
      have hV5e : V₁ = 5 := by clear * - hceq hq4e hV3; omega
      have hW3e : W₁ = 3 := by clear * - hc0 heq h1 hbeq hW3 hq4e; omega
      have heb0 : eb = 0 := by clear * - hc0 heq h1 hbeq hW3e hq4e; omega
      exact (hq45_ok (Or.inl hq4e)).2 ⟨hV5e, hW3e, heb0_all heb0⟩
    · have h1 := hms_b (by clear * - hb0; omega)
      have h2 := hms_c (by clear * - hc0; omega)
      clear * - h1 h2 hbeq hceq heq hWV_eb' hW3 hV3 hq4; omega

/-- Engine 2 (`h1_r2_q3_zero_ivt`): Zero-IVT solver for `q = 3` (`A = p ::ₘ 3 ::ₘ 2 ::ₘ replicate sA 1`).
    Covers:
    - `F1`: `W₁ ≥ 4, V₁ ≥ 4, W₁ + V₁ ≥ 9, 1 ∈ C, (1 ∈ B ∨ 2 ≤ C.count 1 ∨ (W₂ = 3 ∧ V₂ = 3))`
    - `F2`: `4 ∈ B, 1 ∈ B, V₁ ≥ 4, V₂ ≥ 4` (via `par_bowtie_r3_realizable`, `B₂ = {4, 1}`)
    - `F3`: `5 ∈ B, 1 ∈ C, V₁ ≥ 4, V₂ ≥ 3, (V₂ = 3 ∨ 1 ∈ B ∨ 2 ≤ C.count 1)` (`B₂ = {5}, C₂' = {1}`)
    - `F4`: `W₁ ≥ 4, V₁ ≥ 4, W₁ + V₁ ≥ 9, 1 ∈ C, ∃ c ∈ C \ {V₁, V₂, 1}, 2 ≤ c ∧ c ≤ W₂ - 2 ∧ c ≤ sA + 1`. -/
private lemma h1_r2_q3_F1 {d p sA W₁ W₂ V₁ V₂ : ℕ} {B' C' : Multiset ℕ}
    (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁) (hW2 : 3 ≤ W₂) (hV2 : 3 ≤ V₂)
    (hBp : ∀ x ∈ B', 0 < x) (hCp : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card = p - 3)
    (hbs : W₁ + W₂ + B'.sum = d) (hcs : V₁ + V₂ + 1 + C'.sum = d)
    (hm1 : 1 ∈ B' ∨ 1 ∈ C' ∨ (W₂ = 3 ∧ V₂ = 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht₀ : HasR1Edge 3 3 (3 ::ₘ 0) (3 ::ₘ 0) 3 3 :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  have ht₂ : HasMultiTreeEdgeAt 2 (2 ::ₘ 0) (1 ::ₘ {1}) 2 1 := by
    simpa [Multiset.cons_zero] using edgeAt_star_B (d := 2) (v₁ := 1) (v₂ := 1) le_rfl le_rfl rfl
  have hd₁ : 3 + (d - 5) + 2 = d := by omega
  have ht₁ : HasMultiTreeTwoEdges (d - 5) ((W₁ - 3) ::ₘ (W₂ - 2) ::ₘ B') ((V₁ - 3) ::ₘ (V₂ - 1) ::ₘ C')
      (W₁ - 3) (V₁ - 3) (W₂ - 2) (V₂ - 1) :=
    h1_build_M1_twoEdges (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hBp hCp (by omega) (by omega) (by omega)
      (by rcases hm1 with h1b | h1c | ⟨hW23, hV23⟩
          · exact Or.inl (Or.inl h1b)
          · exact Or.inl (Or.inr h1c)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hgl := chain2hub_glue (f₀ := 3) (f₁ := p) (f₂ := 2) (s := sA)
    (by omega) (by simp) (by omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd₁ hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, show 3 + (W₁ - 3) = W₁ by omega, show W₂ - 2 + 2 = W₂ by omega]; simp
  · rw [hfz, show 3 + (V₁ - 3) = V₁ by omega, show V₂ - 1 + 1 = V₂ by omega]
    simp only [zero_add, ← Multiset.singleton_add]; abel

private lemma h1_r2_q3_F2 {d p sA V₁ V₂ : ℕ} {B₁ C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 5 + sA = d)
    (hV1 : 4 ≤ V₁) (hV2 : 4 ≤ V₂)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hC'p : ∀ y ∈ C', 1 ≤ y)
    (hB₁_ge3 : ∃ w ∈ B₁, 3 ≤ w)
    (hcard : B₁.card + C'.card = p - 2)
    (hbs : B₁.sum + 5 = d) (hcs : V₁ + V₂ + C'.sum = d)
    (h1_in : V₁ = 4 ∨ 1 ∈ B₁ ∨ 1 ∈ C') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 4 ::ₘ 1 ::ₘ B₁ ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := par_bowtie_r3_realizable (d := d) (f₁ := p - 1) (f₂ := 3) (s₁ := sA + 1) (s₂ := 2)
    (k₁ := V₁ - 3) (k₂ := V₂ - 2) (l₁ := 3) (l₂ := 2) (B₁ := B₁) (B₂ := {4, 1}) (C₁' := C') (C₂' := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hB₁p (by simp) hC'p (by simp) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) (by simp; omega)
    (Or.inr ⟨by
      rcases h1_in with hV14 | h1b | h1c
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl h1b
      · exact Or.inr (Or.inl h1c),
      by rcases hB₁_ge3 with ⟨w, hw, hw3⟩; exact ⟨w, hw, by omega, by omega⟩⟩)
    (Or.inr ⟨Or.inl (by simp), Or.inl ⟨4, by simp, by omega⟩, fun h => by omega⟩)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by omega, show sA + 1 + 2 - 3 = sA by omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rw [hfz, show V₁ - 3 + 3 = V₁ by omega, show V₂ - 2 + 2 = V₂ by omega, add_zero]

private lemma h1_r2_q3_F4 {d p sA W₁ W₂ V₁ V₂ c_leaf : ℕ} {B' C' : Multiset ℕ}
    (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁) (hV2 : 3 ≤ V₂)
    (hc2 : 2 ≤ c_leaf) (hc_W2 : c_leaf + 2 ≤ W₂) (hc_sA : c_leaf ≤ sA + 1)
    (hBp : ∀ x ∈ B', 0 < x) (hCp : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card = p - 3)
    (hbs : W₁ + W₂ + B'.sum = d) (hcs : V₁ + V₂ + c_leaf + C'.sum = d)
    (hm1 : 1 ∈ B' ∨ 1 ∈ C' ∨ (W₂ = c_leaf + 2 ∧ V₂ = 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ c_leaf ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht₀ : HasR1Edge 3 3 (3 ::ₘ 0) (3 ::ₘ 0) 3 3 :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  have ht₂ : HasMultiTreeEdgeAt (c_leaf + 1) ((c_leaf + 1) ::ₘ 0) (1 ::ₘ {c_leaf}) (c_leaf + 1) 1 := by
    simpa [Multiset.cons_zero] using
      edgeAt_star_B (d := c_leaf + 1) (v₁ := 1) (v₂ := c_leaf) le_rfl (by omega) (by omega)
  set d₁ := d - 3 - (c_leaf + 1)
  have hd_sum : 3 + d₁ + (c_leaf + 1) = d := by omega
  have ht₁ : HasMultiTreeTwoEdges d₁
      ((W₁ - 3) ::ₘ (W₂ - (c_leaf + 1)) ::ₘ B') ((V₁ - 3) ::ₘ (V₂ - 1) ::ₘ C')
      (W₁ - 3) (V₁ - 3) (W₂ - (c_leaf + 1)) (V₂ - 1) :=
    h1_build_M1_twoEdges (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hBp hCp (by omega) (by omega) (by omega)
      (by rcases hm1 with h1b | h1c | ⟨hW2e, hV23⟩
          · exact Or.inl (Or.inl h1b)
          · exact Or.inl (Or.inr h1c)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hgl := chain2hub_glue (f₀ := 3) (f₁ := p) (f₂ := 2) (s := sA)
    (by omega) (by simp) (by omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, show 3 + (W₁ - 3) = W₁ by omega, show W₂ - (c_leaf + 1) + (c_leaf + 1) = W₂ by omega]; simp
  · rw [hfz, show 3 + (V₁ - 3) = V₁ by omega, show V₂ - 1 + 1 = V₂ by omega]
    simp only [zero_add, ← Multiset.singleton_add]; abel

/-- `F5` (`q = 3, 3 ∈ B, 3 ∈ C, 1 ∈ C`): zero-1 `M₁` via `twoEdges_f3` (`d₁ = 3, f₁ = 3`). -/
private lemma h1_r2_q3_F5 {d p sA W₁ V₁ : ℕ} {B' C' : Multiset ℕ}
    (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hW1 : 3 ≤ W₁) (hV1 : 3 ≤ V₁)
    (hBp : ∀ x ∈ B', 0 < x) (hCp : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card = p - 3)
    (hbs : W₁ + 3 + B'.sum = d) (hcs : V₁ + 3 + 1 + C'.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ 3 ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ 3 ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd₀ : p ≤ d - 5 := by clear * - hd_eq; omega
  have ht₀ : HasR1Edge (d - 5) p ((W₁ - 2) ::ₘ B') ((V₁ - 1) ::ₘ C') (W₁ - 2) (V₁ - 1) :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hp3; omega) hd₀
      (by clear * - hW1; omega) (by clear * - hV1; omega) (by clear * - hW1 hV1; omega)
      (fun x hx => hBp x hx) (fun y hy => hCp y hy)
      (by clear * - hbs hW1; omega) (by clear * - hcs hV1; omega)
      (by simp only [Multiset.card_cons]; clear * - hcard hp3; omega)
  have ht₁ : HasMultiTreeTwoEdges 3 (2 ::ₘ 1 ::ₘ 0) (1 ::ₘ 2 ::ₘ 0) 2 1 1 2 := by
    simpa [Multiset.insert_eq_cons] using
      twoEdges_f3 3 (w₁ := 2) (v₁ := 1) (w₂ := 1) (v₂ := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have ht₂ : HasMultiTreeEdgeAt 2 (2 ::ₘ 0) (1 ::ₘ {1}) 2 1 := by
    simpa [Multiset.cons_zero] using edgeAt_star_B (d := 2) (v₁ := 1) (v₂ := 1) le_rfl le_rfl rfl
  have hsum : (d - 5) + 3 + 2 = d := by clear * - hd_eq hp3; omega
  have hgl := chain2hub_glue (f₀ := p) (f₁ := 3) (f₂ := 2) (s := sA)
    (by simp) (by simp) (by clear * - hd_eq hp3; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hsum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show W₁ - 2 + 2 = W₁ by clear * - hW1; omega]; simp
  · rw [hfz, show V₁ - 1 + 1 = V₁ by clear * - hV1; omega]
    simp only [← Multiset.singleton_add]; abel

/-- Symmetric `F4` (`q = 3, 2 ∈ B, 1 ∈ C, sA ≥ 1`): peels `b_leaf = 2` from `B` into `M₂`,
    saving `1 ∈ C` for `M₁`. -/
private lemma h1_r2_q3_F4_bleaf {d p sA W₁ W₂ V₁ V₂ : ℕ} {B' C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 5 + sA = d)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁) (hW2 : 3 ≤ W₂) (hV2 : 4 ≤ V₂)
    (hBp : ∀ x ∈ B', 0 < x) (hCp : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card = p - 4)
    (hbs : W₁ + W₂ + 2 + B'.sum = d) (hcs : V₁ + V₂ + 1 + C'.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ 2 ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht₀ : HasR1Edge 3 3 (3 ::ₘ 0) (3 ::ₘ 0) 3 3 :=
    hasR1Edge_universal (h := 1) le_rfl (by decide) le_rfl (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  have ht₂ : HasMultiTreeEdgeAt 3 (1 ::ₘ {2}) (3 ::ₘ 0) 1 3 := by
    have h0 : HasMultiTreeEdgeAt 3 (3 ::ₘ 0) (1 ::ₘ {2}) 3 1 := by
      simpa [Multiset.cons_zero] using edgeAt_star_B (d := 3) (v₁ := 1) (v₂ := 2) le_rfl (by decide) rfl
    exact edgeAt_symm h0
  set d₁ := d - 6
  have hd_sum : 3 + d₁ + 3 = d := by clear * - hd_eq hp4 hsA1; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - 3) ::ₘ (W₂ - 1) ::ₘ B') ((V₁ - 3) ::ₘ (V₂ - 3) ::ₘ (1 ::ₘ C'))
      (W₁ - 3) (V₁ - 3) (W₂ - 1) (V₂ - 3) :=
    h1_build_M1_twoEdges (by clear * - hW1; omega) (by clear * - hV1; omega)
      (by clear * - hW2; omega) (by clear * - hV2; omega)
      (by clear * - hWV9 hW1 hV1; omega) (by clear * - hW2 hV2; omega)
      hBp (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hCp y))
      (by clear * - hbs hW1 hW2 hd_sum; omega)
      (by simp only [Multiset.sum_cons]; clear * - hcs hV1 hV2 hd_sum; omega)
      (by simp only [Multiset.card_cons]; clear * - hcard hd_eq hsA1 hd_sum hp4; omega)
      (Or.inl (Or.inr (Multiset.mem_cons_self 1 C')))
  have hgl := chain2hub_glue (f₀ := 3) (f₁ := p) (f₂ := 2) (s := sA)
    (by simp only [Multiset.card_cons]; clear * - hcard hp4; omega)
    (by simp) (by clear * - hd_eq hsA1 hd_sum hp4; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, show 3 + (W₁ - 3) = W₁ by clear * - hW1; omega,
      show W₂ - 1 + 1 = W₂ by clear * - hW2; omega]
    simp only [zero_add, ← Multiset.singleton_add]; abel
  · rw [hfz, show 3 + (V₁ - 3) = V₁ by clear * - hV1; omega,
      show V₂ - 3 + 3 = V₂ by clear * - hV2; omega]
    simp only [zero_add, add_zero]

/-- 12-line `OrthoBowTie` contradiction for `q = 3` whenever `∃ w ∈ B` with
    `3 ≤ w ≤ min(V₁ - 1, sA + 3)` and `V₂ ≥ 4` (splitting `B₁ = B - {w}`, `B - B₁ = {w}`). -/
private lemma q3_orthoBT_kill_elem {d p sA w V₁ V₂ : ℕ} {A B C : Multiset ℕ}
    (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hA_eq : A = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1)
    (hB : Branch d B) (hC : Branch d C)
    (hr2B : 3 ≤ (B.filter (2 ≤ ·)).card) (hr3B : 2 ≤ (B.filter (3 ≤ ·)).card)
    (hcards : B.card + C.card = p + 2)
    (h1BC : 1 ∈ B ∨ 1 ∈ C)
    (hwB : w ∈ B) (hw3 : 3 ≤ w) (hw_V1 : w + 1 ≤ V₁) (hw_sA : w ≤ sA + 3)
    (hV2 : 4 ≤ V₂) (hV12 : ({V₁, V₂} : Multiset ℕ) ≤ C)
    (hno_bt : ¬ (∃ A₀ B₀ C₀ B₁ : Multiset ℕ, ({A₀, B₀, C₀} : Multiset (Multiset ℕ)) = {A, B, C} ∧
      B₁ ≤ B₀ ∧ 1 ≤ B₁.card ∧ B₁.card < B₀.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₀.count 1, ∃ t ≤ C₀.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = B₁.sum ∧ g₂ + 1 + e₂ + t = d - B₁.sum ∧ B₁.card + C₀.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₀ f₁ b₁ b₂ e₁ s ∧ sub C₀ g₂ k₁ k₂ e₂ t ∧
        ok B₁ f₁ k₁ k₂ e₁ (C₀.count 1 - t) ∧ ok (B₀ - B₁) g₂ b₁ b₂ e₂ (A₀.count 1 - s))) :
    False := by
  have _ := hC
  set B₁ := B.erase w
  have hB_cons : w ::ₘ B₁ = B := Multiset.cons_erase hwB
  have hB₁_le : B₁ ≤ B := Multiset.erase_le w B
  have hB_card3 : 3 ≤ B.card := le_trans hr2B (Multiset.card_le_card (Multiset.filter_le _ _))
  have hB₁_card : B₁.card = B.card - 1 := multiset_card_erase_eq hwB
  have hB₁_sum : B₁.sum + w = d := by
    have := congrArg Multiset.sum hB_cons; rw [Multiset.sum_cons, hB.2.1] at this; omega
  have hB_sub : B - B₁ = {w} := by
    apply add_left_cancel (a := B₁)
    rw [multiset_add_sub_cancel_of_le hB₁_le, ← hB_cons, ← Multiset.singleton_add, add_comm]
  have hsA_cnt : A.count 1 = sA := by
    rw [hA_eq, Multiset.count_cons_of_ne (by clear * - hp3; omega),
      Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide),
      Multiset.count_replicate_self]
  have h1_ok : 1 ∈ B₁ ∨ 0 < C.count 1 := by
    rcases h1BC with h1B | h1C
    · left; exact (Multiset.mem_erase_of_ne (by clear * - hw3; omega)).mpr h1B
    · right; exact Multiset.count_pos.mpr h1C
  have hr3_B₁ : ∃ u ∈ B₁, 3 ≤ u := by
    have hfilt : B.filter (3 ≤ ·) = w ::ₘ (B₁.filter (3 ≤ ·)) := by
      conv_lhs => rw [← hB_cons]
      rw [Multiset.filter_cons_of_pos _ hw3]
    have hc : 1 ≤ (B₁.filter (3 ≤ ·)).card := by
      have := congrArg Multiset.card hfilt; simp only [Multiset.card_cons] at this; omega
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)) with ⟨u, hu⟩
    exact ⟨u, (Multiset.mem_filter.mp hu).1, (Multiset.mem_filter.mp hu).2⟩
  apply hno_bt
  refine ⟨A, B, C, B₁, rfl, hB₁_le, by clear * - hB₁_card hB_card3; omega,
    by clear * - hB₁_card hB_card3; omega,
    1, le_rfl, 0, Nat.zero_le _, sA + 3 - w, by rw [hsA_cnt]; clear * - hw3 hw_sA; omega,
    0, Nat.zero_le _, p, by clear * - hp3; omega, w - 1, by clear * - hw3; omega,
    by clear * - hd_eq hB₁_sum hw3 hw_sA; omega,
    by clear * - hB₁_sum hw3; omega,
    by clear * - hB₁_card hB_card3 hcards; omega,
    1, 2, V₁ - (w - 1), V₂ - 1, by decide, le_rfl, by clear * - hw_V1 hw3; omega,
    by clear * - hV2; omega, ?_, ?_, ?_, ?_⟩
  · -- sub A p 1 2 1 (sA + 3 - w)
    simp only [one_ne_zero, ↓reduceIte, hA_eq]
    rw [show ({p, 1 + 1, 2 + 1} : Multiset ℕ) = p ::ₘ 3 ::ₘ 2 ::ₘ 0 by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero]; abel]
    simp only [Multiset.cons_add, zero_add]
    exact Multiset.cons_le_cons p (Multiset.cons_le_cons 3 (Multiset.cons_le_cons 2
      ((Multiset.replicate_le_replicate 1).mpr (by clear * - hw3 hw_sA; omega))))
  · -- sub C (w - 1) (V₁ - (w - 1)) (V₂ - 1) 0 0
    simp only [↓reduceIte, Multiset.replicate_zero, add_zero,
      show w - 1 + (V₁ - (w - 1)) = V₁ by clear * - hw_V1 hw3; omega,
      show V₂ - 1 + 1 = V₂ by clear * - hV2; omega]
    exact hV12
  · -- ok B₁
    right
    refine ⟨by rcases h1_ok with h | h; exact Or.inl h; exact Or.inr (Or.inl (by simpa using h)), ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    exact ⟨Or.inl hr3_B₁, fun ⟨_, h2⟩ => by clear * - hV2 h2; omega⟩
  · -- ok (B - B₁)
    left; rw [hB_sub]; simp

/-- Auxiliary: if `Branch d B` has all elements equal to `W ≥ 2`, contradiction with `B.gcd = 1`. -/
private lemma branch_not_all_eq {d W : ℕ} {B : Multiset ℕ} (hB : Branch d B) (hW2 : 2 ≤ W)
    (hall : ∀ x ∈ B, x = W) : False := by
  have hdvd : W ∣ B.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hall x hx])
  rw [hB.2.2.2] at hdvd
  have := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- Helper: extract a multiset `B' = B.erase W₁` when `B = W₁ ::ₘ W₂ ::ₘ B_rem`. -/
private lemma multiset_pair_le_of_cons_cons {a b : ℕ} {M : Multiset ℕ} :
    ({a, b} : Multiset ℕ) ≤ a ::ₘ b ::ₘ M := by
  simp only [Multiset.insert_eq_cons]
  exact Multiset.cons_le_cons a (Multiset.cons_le_cons b (Multiset.zero_le M))

/-- Helper for `h1_2inA_q3`: handles `3 ∈ B₀ ∧ 3 ∈ C₀ ∧ 1 ∈ C₀` via `h1_r2_q3_F5`. -/
private lemma q3_both_have_3 {d p sA : ℕ} {A B₀ C₀ : Multiset ℕ}
    (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hA_eq : A = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1)
    (hB₀ : Branch d B₀) (hC₀ : Branch d C₀)
    (hr3B₀ : 2 ≤ (B₀.filter (3 ≤ ·)).card) (hr3C₀ : 2 ≤ (C₀.filter (3 ≤ ·)).card)
    (hcards₀ : B₀.card + C₀.card = p + 2)
    (h1C₀ : 1 ∈ C₀) (h3B : 3 ∈ B₀) (h3C : 3 ∈ C₀) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B₀ ∧ fullCycleType z = C₀ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_e3 : 3 ::ₘ B₀.erase 3 = B₀ := Multiset.cons_erase h3B
  have hC_e3 : 3 ::ₘ C₀.erase 3 = C₀ := Multiset.cons_erase h3C
  have h1Ce : 1 ∈ C₀.erase 3 := (Multiset.mem_erase_of_ne (by decide)).mpr h1C₀
  have hB_ge3 : ∃ w ∈ B₀.erase 3, 3 ≤ w := by
    have hf : B₀.filter (3 ≤ ·) = 3 ::ₘ ((B₀.erase 3).filter (3 ≤ ·)) := by
      conv_lhs => rw [← hB_e3]; rw [Multiset.filter_cons_of_pos _ le_rfl]
    have hc : 1 ≤ ((B₀.erase 3).filter (3 ≤ ·)).card := by
      have := congrArg Multiset.card hf; simp only [Multiset.card_cons] at this; omega
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)) with ⟨w, hw⟩
    exact ⟨w, (Multiset.mem_filter.mp hw).1, (Multiset.mem_filter.mp hw).2⟩
  have hC_ge3 : ∃ v ∈ (C₀.erase 3).erase 1, 3 ≤ v := by
    have hf : C₀.filter (3 ≤ ·) = 3 ::ₘ (((C₀.erase 3).erase 1).filter (3 ≤ ·)) := by
      have hc1 : 3 ::ₘ 1 ::ₘ (C₀.erase 3).erase 1 = C₀ := by
        rw [Multiset.cons_erase h1Ce, hC_e3]
      conv_lhs => rw [← hc1]
      rw [Multiset.filter_cons_of_pos _ le_rfl, Multiset.filter_cons_of_neg _ (by decide)]
    have hc : 1 ≤ (((C₀.erase 3).erase 1).filter (3 ≤ ·)).card := by
      have := congrArg Multiset.card hf; simp only [Multiset.card_cons] at this; omega
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)) with ⟨v, hv⟩
    exact ⟨v, (Multiset.mem_filter.mp hv).1, (Multiset.mem_filter.mp hv).2⟩
  rcases hB_ge3 with ⟨w, hw, hw3⟩
  rcases hC_ge3 with ⟨v, hv, hv3⟩
  set B' := (B₀.erase 3).erase w
  set C' := ((C₀.erase 3).erase 1).erase v
  have hBeq' : w ::ₘ 3 ::ₘ B' = B₀ := by
    rw [Multiset.cons_swap w 3, Multiset.cons_erase hw, hB_e3]
  have hCeq' : v ::ₘ 3 ::ₘ 1 ::ₘ C' = C₀ := by
    calc v ::ₘ 3 ::ₘ 1 ::ₘ C' = 3 ::ₘ 1 ::ₘ v ::ₘ C' := by
          simp only [← Multiset.singleton_add]; abel
      _ = 3 ::ₘ 1 ::ₘ (C₀.erase 3).erase 1 := by rw [Multiset.cons_erase hv]
      _ = 3 ::ₘ C₀.erase 3 := by rw [Multiset.cons_erase h1Ce]
      _ = C₀ := hC_e3
  rw [hA_eq, ← hBeq', ← hCeq']
  exact h1_r2_q3_F5 hp3 hd_eq hw3 hv3
    (fun x hx => hB₀.1 x (by rw [← hBeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
    (fun y hy => hC₀.1 y (by rw [← hCeq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
    (by have hb := congrArg Multiset.card hBeq'; have hc := congrArg Multiset.card hCeq'
        simp only [Multiset.card_cons] at hb hc; omega)
    (by have hb := congrArg Multiset.sum hBeq'; rw [hB₀.2.1] at hb; simp only [Multiset.sum_cons] at hb; omega)
    (by have hc := congrArg Multiset.sum hCeq'; rw [hC₀.2.1] at hc; simp only [Multiset.sum_cons] at hc; omega)

/-- Helper for `h1_2inA_q3`: contradiction when `2,3 ∉ B₀, C₀`, `sB = 0`, `sC = 1`, `sA ≥ 2`. -/
private lemma q3_no23_sB0_sC1_contra {d p sA W₁ W₂ V₁ V₂ : ℕ} {A B₀ C₀ : Multiset ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 5 + sA = d)
    (hA_eq : A = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1)
    (hB₀ : Branch d B₀) (hC₀ : Branch d C₀)
    (hr2B₀ : 3 ≤ (B₀.filter (2 ≤ ·)).card) (hr3B₀ : 2 ≤ (B₀.filter (3 ≤ ·)).card)
    (hr2C₀ : 3 ≤ (C₀.filter (2 ≤ ·)).card) (hr3C₀ : 2 ≤ (C₀.filter (3 ≤ ·)).card)
    (hcards₀ : B₀.card + C₀.card = p + 2) (h1C₀ : 1 ∈ C₀)
    (hW2_4 : 4 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV2_4 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hB₀_eq : B₀ = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 0 1))
    (hC₀_eq : C₀ = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1))
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ V₂)
    (h3B : 3 ∉ B₀) (h3C : 3 ∉ C₀) (h2B : 2 ∉ Lb) (h2C : 2 ∉ Lc)
    (hnobt₀ : ¬ (∃ A₁ B₁ C₁ M₁ : Multiset ℕ, ({A₁, B₁, C₁} : Multiset (Multiset ℕ)) = {A, B₀, C₀} ∧
      M₁ ≤ B₁ ∧ 1 ≤ M₁.card ∧ M₁.card < B₁.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₁.count 1, ∃ t ≤ C₁.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = M₁.sum ∧ g₂ + 1 + e₂ + t = d - M₁.sum ∧ M₁.card + C₁.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₁ f₁ b₁ b₂ e₁ s ∧ sub C₁ g₂ k₁ k₂ e₂ t ∧
        ok M₁ f₁ k₁ k₂ e₁ (C₁.count 1 - t) ∧ ok (B₁ - M₁) g₂ b₁ b₂ e₂ (A₁.count 1 - s)))
    (hnobt₀_sw : ¬ (∃ A₁ B₁ C₁ M₁ : Multiset ℕ, ({A₁, B₁, C₁} : Multiset (Multiset ℕ)) = {A, C₀, B₀} ∧
      M₁ ≤ B₁ ∧ 1 ≤ M₁.card ∧ M₁.card < B₁.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₁.count 1, ∃ t ≤ C₁.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = M₁.sum ∧ g₂ + 1 + e₂ + t = d - M₁.sum ∧ M₁.card + C₁.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₁ f₁ b₁ b₂ e₁ s ∧ sub C₁ g₂ k₁ k₂ e₂ t ∧
        ok M₁ f₁ k₁ k₂ e₁ (C₁.count 1 - t) ∧ ok (B₁ - M₁) g₂ b₁ b₂ e₂ (A₁.count 1 - s))) :
    False := by
  have hB_ge4 : ∀ x ∈ B₀, 4 ≤ x := fun x hx => by
    rw [hB₀_eq, Multiset.replicate_zero, add_zero] at hx
    simp only [Multiset.mem_cons, Multiset.mem_coe] at hx
    rcases hx with rfl | rfl | hxL
    · clear * - hW2_4 hW21; omega
    · exact hW2_4
    · have := (hLb_p x hxL).1
      have hne2 : x ≠ 2 := fun h => h2B (h ▸ hxL)
      have hne3 : x ≠ 3 := fun h => h3B (by rw [hB₀_eq]; simp [h ▸ hxL])
      clear * - this hne2 hne3; omega
  have hC_ge4 : ∀ y ∈ V₁ ::ₘ V₂ ::ₘ (Lc : Multiset ℕ), 4 ≤ y := fun y hy => by
    simp only [Multiset.mem_cons, Multiset.mem_coe] at hy
    rcases hy with rfl | rfl | hyL
    · clear * - hV2_4 hV21; omega
    · exact hV2_4
    · have := (hLc_p y hyL).1
      have hne2 : y ≠ 2 := fun h => h2C (h ▸ hyL)
      have hne3 : y ≠ 3 := fun h => h3C (by rw [hC₀_eq]; simp [h ▸ hyL])
      clear * - this hne2 hne3; omega
  by_cases hkillB : ∃ w ∈ B₀, w + 1 ≤ V₁ ∧ w ≤ sA + 3
  · rcases hkillB with ⟨w, hwB, hwV1, hwsA⟩
    exact q3_orthoBT_kill_elem (V₁ := V₁) hp3 hd_eq hA_eq hB₀ hC₀ hr2B₀ hr3B₀ hcards₀
      (Or.inr h1C₀) hwB (by have := hB_ge4 w hwB; clear * - this; omega) hwV1 hwsA hV2_4
      (by rw [hC₀_eq]; exact multiset_pair_le_of_cons_cons) hnobt₀
  · by_cases hkillC : ∃ v ∈ V₁ ::ₘ V₂ ::ₘ (Lc : Multiset ℕ), v + 1 ≤ W₁ ∧ v ≤ sA + 3
    · rcases hkillC with ⟨v, hvC', hvW1, hvsA⟩
      have hvC : v ∈ C₀ := by
        rw [hC₀_eq]; simp only [Multiset.mem_cons, Multiset.mem_add] at hvC' ⊢
        rcases hvC' with rfl | rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl h))
      exact q3_orthoBT_kill_elem (V₁ := W₁) hp3 hd_eq hA_eq hC₀ hB₀ hr2C₀ hr3C₀ (by clear * - hcards₀; omega)
        (Or.inl h1C₀) hvC (by have := hC_ge4 v hvC'; clear * - this; omega) hvW1 hvsA hW2_4
        (by rw [hB₀_eq]; exact multiset_pair_le_of_cons_cons) hnobt₀_sw
    · push Not at hkillB hkillC
      by_cases hmin_le : W₁ ≤ sA + 3 ∨ V₁ ≤ sA + 3
      · have hW1_eq_V1 : W₁ = V₁ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hW1_le : W₁ ≤ sA + 3 := by rcases hmin_le with h | h <;> (clear * - h hlt; omega)
            have := hkillB W₁ (by rw [hB₀_eq]; simp) (by clear * - hlt; omega)
            clear * - this hW1_le; omega
          · have hV1_le : V₁ ≤ sA + 3 := by rcases hmin_le with h | h <;> (clear * - h hgt; omega)
            have := hkillC V₁ (Multiset.mem_cons_self _ _) (by clear * - hgt; omega)
            clear * - this hV1_le; omega
        have hW1_le : W₁ ≤ sA + 3 := by rcases hmin_le with h | h <;> (clear * - h hW1_eq_V1; omega)
        have hall_W1 : ∀ x ∈ B₀, x = W₁ := fun x hx => by
          have hxle : x ≤ W₁ := by
            rw [hB₀_eq, Multiset.replicate_zero, add_zero] at hx
            simp only [Multiset.mem_cons, Multiset.mem_coe] at hx
            rcases hx with rfl | rfl | hxL
            · exact le_rfl
            · exact hW21
            · exact le_trans (hLb_p x hxL).2 hW21
          by_contra hlt
          have := hkillB x hx (by clear * - hxle hlt hW1_eq_V1; omega)
          clear * - this hxle hW1_le; omega
        exact branch_not_all_eq hB₀ (by clear * - hW2_4 hW21; omega) hall_W1
      · push Not at hmin_le
        have hB_big : ∀ x ∈ B₀, sA + 4 ≤ x := fun x hx => by
          by_contra hlt
          by_cases hxV : x + 1 ≤ V₁
          · have := hkillB x hx hxV; clear * - this hlt; omega
          · clear * - hxV hlt hmin_le; omega
        have hC_big : ∀ y ∈ V₁ ::ₘ V₂ ::ₘ (Lc : Multiset ℕ), sA + 4 ≤ y := fun y hy => by
          by_contra hlt
          by_cases hyW : y + 1 ≤ W₁
          · have := hkillC y hy hyW; clear * - this hlt; omega
          · clear * - hyW hlt hmin_le; omega
        have hsumB : (sA + 4) * B₀.card ≤ d := by
          rw [← hB₀.2.1, mul_comm]; exact multiset_sum_ge_mul_card hB_big
        set C2 := V₁ ::ₘ V₂ ::ₘ (Lc : Multiset ℕ)
        have hC_eq1 : C₀ = 1 ::ₘ C2 := by
          rw [hC₀_eq, Multiset.replicate_one]; simp only [C2, ← Multiset.singleton_add]; abel
        have hC2_card : C2.card + 1 = C₀.card := by
          have := congrArg Multiset.card hC_eq1; simp only [Multiset.card_cons] at this; clear * - this; omega
        have hC2_sum : C2.sum + 1 = d := by
          have := congrArg Multiset.sum hC_eq1; rw [hC₀.2.1] at this; simp only [Multiset.sum_cons] at this; clear * - this; omega
        have hsumC : (sA + 4) * C2.card ≤ d - 1 := by
          have := multiset_sum_ge_mul_card hC_big; rw [mul_comm] at this; clear * - this hC2_sum; omega
        have hcc3 : 3 ≤ C2.card := by
          have hle : C₀.filter (2 ≤ ·) ≤ C2 := by
            rw [hC_eq1, Multiset.filter_cons_of_neg _ (by decide)]
            exact Multiset.filter_le _ _
          exact le_trans hr2C₀ (Multiset.card_le_card hle)
        have hadd : (sA + 4) * (B₀.card + C2.card) ≤ 2 * d - 1 := by
          rw [mul_add]; clear * - hsumB hsumC; omega
        have hbc_eq : B₀.card + C2.card = d - 4 - sA := by
          clear * - hd_eq hcards₀ hC2_card; omega
        rw [hbc_eq] at hadd
        have hd_big : 3 * (sA + 4) + 1 ≤ d := by
          have : 3 * (sA + 4) ≤ C2.sum := le_trans (Nat.mul_le_mul_right _ hcc3) (multiset_sum_ge_mul_card hC_big)
          clear * - this hC2_sum; omega
        have h6 : 6 * (d - 4 - sA) ≤ (sA + 4) * (d - 4 - sA) :=
          Nat.mul_le_mul_right _ (by clear * - hsA2; omega)
        clear * - h6 hadd hd_big hsA2
        omega

/-- Complete unconditional proof of `H1 (2 ∈ A, q = 3)` for ALL `d ≥ 12`! -/
private lemma h1_2inA_q3 {d p sA : ℕ} {A B C : Multiset ℕ}
    (hd12 : 12 ≤ d) (hp3 : 3 ≤ p) (hd_eq : p + 5 + sA = d)
    (hA_eq : A = p ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate sA 1)
    (hB : Branch d B) (hC : Branch d C)
    (hr2B : 3 ≤ (B.filter (2 ≤ ·)).card) (hr3B : 2 ≤ (B.filter (3 ≤ ·)).card)
    (hr2C : 3 ≤ (C.filter (2 ≤ ·)).card) (hr3C : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hcards : B.card + C.card = p + 2)
    (hboth1 : (1 ∈ A ∧ 1 ∈ B) ∨ (1 ∈ A ∧ 1 ∈ C) ∨ (1 ∈ B ∧ 1 ∈ C))
    (hmulti1 : 2 ≤ A.count 1 ∨ 2 ≤ B.count 1 ∨ 2 ≤ C.count 1)
    (hno_bt : ¬ (∃ A₀ B₀ C₀ B₁ : Multiset ℕ, ({A₀, B₀, C₀} : Multiset (Multiset ℕ)) = {A, B, C} ∧
      B₁ ≤ B₀ ∧ 1 ≤ B₁.card ∧ B₁.card < B₀.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₀.count 1, ∃ t ≤ C₀.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = B₁.sum ∧ g₂ + 1 + e₂ + t = d - B₁.sum ∧ B₁.card + C₀.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₀ f₁ b₁ b₂ e₁ s ∧ sub C₀ g₂ k₁ k₂ e₂ t ∧
        ok B₁ f₁ k₁ k₂ e₁ (C₀.count 1 - t) ∧ ok (B₀ - B₁) g₂ b₁ b₂ e₂ (A₀.count 1 - s))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hd12
  have h1BC : 1 ∈ B ∨ 1 ∈ C := by
    rcases hboth1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  have hbt_swap : ¬ (∃ A₀ B₀ C₀ B₁ : Multiset ℕ, ({A₀, B₀, C₀} : Multiset (Multiset ℕ)) = {A, C, B} ∧
      B₁ ≤ B₀ ∧ 1 ≤ B₁.card ∧ B₁.card < B₀.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₀.count 1, ∃ t ≤ C₀.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = B₁.sum ∧ g₂ + 1 + e₂ + t = d - B₁.sum ∧ B₁.card + C₀.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₀ f₁ b₁ b₂ e₁ s ∧ sub C₀ g₂ k₁ k₂ e₂ t ∧
        ok B₁ f₁ k₁ k₂ e₁ (C₀.count 1 - t) ∧ ok (B₀ - B₁) g₂ b₁ b₂ e₂ (A₀.count 1 - s)) := by
    intro h; apply hno_bt
    rcases h with ⟨A₀, B₀, C₀, B₁, htr, rest⟩
    refine ⟨A₀, B₀, C₀, B₁, ?_, rest⟩
    rw [htr]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  -- Core WLOG worker assuming 1 ∈ C
  suffices hmain : ∀ (B₀ C₀ : Multiset ℕ),
      Branch d B₀ → Branch d C₀ →
      3 ≤ (B₀.filter (2 ≤ ·)).card → 2 ≤ (B₀.filter (3 ≤ ·)).card →
      3 ≤ (C₀.filter (2 ≤ ·)).card → 2 ≤ (C₀.filter (3 ≤ ·)).card →
      B₀.card + C₀.card = p + 2 → 1 ∈ C₀ →
      (2 ≤ A.count 1 ∨ 2 ≤ B₀.count 1 ∨ 2 ≤ C₀.count 1) →
      (¬ (∃ A₁ B₁ C₁ M₁ : Multiset ℕ, ({A₁, B₁, C₁} : Multiset (Multiset ℕ)) = {A, B₀, C₀} ∧
        M₁ ≤ B₁ ∧ 1 ≤ M₁.card ∧ M₁.card < B₁.card ∧
        ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₁.count 1, ∃ t ≤ C₁.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
        f₁ + 1 + e₁ + s = M₁.sum ∧ g₂ + 1 + e₂ + t = d - M₁.sum ∧ M₁.card + C₁.card = f₁ + 1 + e₂ + t ∧
        ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
        let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
          (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
        let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
          M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
            if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
            else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
              (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
        sub A₁ f₁ b₁ b₂ e₁ s ∧ sub C₁ g₂ k₁ k₂ e₂ t ∧
          ok M₁ f₁ k₁ k₂ e₁ (C₁.count 1 - t) ∧ ok (B₁ - M₁) g₂ b₁ b₂ e₂ (A₁.count 1 - s))) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = A ∧ fullCycleType y = B₀ ∧ fullCycleType z = C₀ ∧
        x * y * z = 1 ∧ Transitive x y z by
    rcases h1BC with h1B | h1C
    · exact realizable_swap_bc (hmain C B hC hB hr2C hr3C hr2B hr3B (by clear * - hcards; omega) h1B
        (by rcases hmulti1 with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        hbt_swap)
    · exact hmain B C hB hC hr2B hr3B hr2C hr3C hcards h1C hmulti1 hno_bt
  intro B₀ C₀ hB₀ hC₀ hr2B₀ hr3B₀ hr2C₀ hr3C₀ hcards₀ h1C₀ hm1₀ hnobt₀
  rcases extract_top2_ge3 hB₀ hr3B₀ with ⟨W₁, W₂, sB, Lb, hW2, hW21, hB₀_eq, _, hLb_p, hcntB⟩
  rcases extract_top2_ge3 hC₀ hr3C₀ with ⟨V₁, V₂, sC, Lc, hV2, hV21, hC₀_eq, _, hLc_p, hcntC⟩
  have hsC1 : 1 ≤ sC := by rw [← hcntC]; exact Multiset.count_pos.mpr h1C₀
  have hp4 : 4 ≤ p := by
    have hcb : 3 ≤ B₀.card := le_trans hr2B₀ (Multiset.card_le_card (Multiset.filter_le _ _))
    have hcc : 4 ≤ C₀.card := by
      have h1 := ortho_card_eq_count_one_add_ge2 hC₀.1
      clear * - h1 hcntC hsC1 hr2C₀; omega
    clear * - hcb hcc hcards₀; omega
  have hnobt₀_sw : ¬ (∃ A₁ B₁ C₁ M₁ : Multiset ℕ, ({A₁, B₁, C₁} : Multiset (Multiset ℕ)) = {A, C₀, B₀} ∧
      M₁ ≤ B₁ ∧ 1 ≤ M₁.card ∧ M₁.card < B₁.card ∧
      ∃ e₁ ≤ 1, ∃ e₂ ≤ 1, ∃ s ≤ A₁.count 1, ∃ t ≤ C₁.count 1, ∃ f₁ ≥ 2, ∃ g₂ ≥ 2,
      f₁ + 1 + e₁ + s = M₁.sum ∧ g₂ + 1 + e₂ + t = d - M₁.sum ∧ M₁.card + C₁.card = f₁ + 1 + e₂ + t ∧
      ∃ b₁ b₂ k₁ k₂ : ℕ, 1 + e₂ ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 + e₁ ≤ k₁ ∧ 2 ≤ k₂ ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ u ∈ M, 2 ≤ u ∧ 5 ≤ u + y
          else ((∃ u ∈ M, 3 ≤ u) ∨ 3 ≤ x ∧ 3 ≤ y) ∧
            (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ u ∈ M, 5 ≤ u);
      sub A₁ f₁ b₁ b₂ e₁ s ∧ sub C₁ g₂ k₁ k₂ e₂ t ∧
        ok M₁ f₁ k₁ k₂ e₁ (C₁.count 1 - t) ∧ ok (B₁ - M₁) g₂ b₁ b₂ e₂ (A₁.count 1 - s)) := by
    intro h; apply hnobt₀
    rcases h with ⟨A₁, B₁, C₁, M₁, htr, rest⟩
    refine ⟨A₁, B₁, C₁, M₁, ?_, rest⟩
    rw [htr]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  -- Step 1: Handle 3 ∈ B₀ or 3 ∈ C₀ via F5 (both) or q3_orthoBT_kill_elem (one)
  by_cases h3B : 3 ∈ B₀
  · by_cases h3C : 3 ∈ C₀
    · exact q3_both_have_3 hp3 hd_eq hA_eq hB₀ hC₀ hr3B₀ hr3C₀ hcards₀ h1C₀ h3B h3C
    · -- 3 ∈ B₀ ∧ 3 ∉ C₀ ⇒ V₂ ≥ 4 ⇒ q3_orthoBT_kill_elem (w = 3)
      have hV2_4 : 4 ≤ V₂ := by
        have hV2m : V₂ ∈ C₀ := by rw [hC₀_eq]; simp
        by_contra hlt; exact h3C ((show (3 : ℕ) = V₂ by clear * - hV2 hlt; omega) ▸ hV2m)
      exact False.elim (q3_orthoBT_kill_elem (V₁ := V₁) hp3 hd_eq hA_eq hB₀ hC₀ hr2B₀ hr3B₀ hcards₀
        (Or.inr h1C₀) h3B le_rfl (by clear * - hV2_4 hV21; omega) (by clear * -; omega) hV2_4
        (by rw [hC₀_eq]; exact multiset_pair_le_of_cons_cons) hnobt₀)
  · -- 3 ∉ B₀ ⇒ W₂ ≥ 4
    have hW2_4 : 4 ≤ W₂ := by
      have hW2m : W₂ ∈ B₀ := by rw [hB₀_eq]; simp
      by_contra hlt; exact h3B ((show (3 : ℕ) = W₂ by clear * - hW2 hlt; omega) ▸ hW2m)
    by_cases h3C : 3 ∈ C₀
    · exact False.elim (q3_orthoBT_kill_elem (V₁ := W₁) hp3 hd_eq hA_eq hC₀ hB₀ hr2C₀ hr3C₀ (by clear * - hcards₀; omega)
        (Or.inl h1C₀) h3C le_rfl (by clear * - hW2_4 hW21; omega) (by clear * -; omega) hW2_4
        (by rw [hB₀_eq]; exact multiset_pair_le_of_cons_cons) hnobt₀_sw)
    · -- 3 ∉ B₀ ∧ 3 ∉ C₀ ⇒ W₁ ≥ W₂ ≥ 4 ∧ V₁ ≥ V₂ ≥ 4
      have hV2_4 : 4 ≤ V₂ := by
        have hV2m : V₂ ∈ C₀ := by rw [hC₀_eq]; simp
        by_contra hlt; exact h3C ((show (3 : ℕ) = V₂ by clear * - hV2 hlt; omega) ▸ hV2m)
      -- Step 2: W₁ = 4 ∧ V₁ = 4 ⇒ F2 (swapped: 4 ∈ C₀, 1 ∈ C₀, W₁ = W₂ = 4)
      by_cases hWV8 : W₁ + V₁ ≤ 8
      · have hW1_4 : W₁ = 4 := by clear * - hW2_4 hW21 hV2_4 hV21 hWV8; omega
        have hV1_4 : V₁ = 4 := by clear * - hW2_4 hW21 hV2_4 hV21 hWV8; omega
        set B₁ := V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1)
        set C' := (Lb : Multiset ℕ) + Multiset.replicate sB 1
        have hsC_rep : Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} := by
          rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by clear * - hsC1; omega]
        have hC_eq' : C₀ = 4 ::ₘ 1 ::ₘ B₁ := by
          rw [hC₀_eq, hV1_4, hsC_rep]; simp only [B₁, ← Multiset.singleton_add]; abel
        have hB_eq' : B₀ = W₁ ::ₘ W₂ ::ₘ C' := hB₀_eq
        rw [hA_eq, hB_eq', hC_eq']
        exact realizable_swap_bc (h1_r2_q3_F2 hp4 hd_eq (by clear * - hW1_4; omega) hW2_4
          (fun x hx => hC₀.1 x (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
          (fun y hy => hB₀.1 y (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy)))
          ⟨V₂, Multiset.mem_cons_self _ _, by clear * - hV2_4; omega⟩
          (by have hb := congrArg Multiset.card hB_eq'; have hc := congrArg Multiset.card hC_eq'
              simp only [Multiset.card_cons] at hb hc; clear * - hb hc hcards₀; omega)
          (by have hc := congrArg Multiset.sum hC_eq'; rw [hC₀.2.1] at hc; simp only [Multiset.sum_cons] at hc; clear * - hc; omega)
          (by have hb := congrArg Multiset.sum hB_eq'; rw [hB₀.2.1] at hb; simp only [Multiset.sum_cons] at hb; clear * - hb; omega)
          (Or.inl hW1_4))
      · -- Step 3: W₁ + V₁ ≥ 9
        have hWV9 : 9 ≤ W₁ + V₁ := by clear * - hWV8; omega
        by_cases h1more : 1 ≤ sB ∨ 2 ≤ sC
        · -- F1
          set B' := (Lb : Multiset ℕ) + Multiset.replicate sB 1
          set C' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1
          have hsC_rep : Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} := by
            rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by clear * - hsC1; omega]
          have hC_eq' : C₀ = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' := by
            rw [hC₀_eq, hsC_rep]; simp only [C', ← Multiset.singleton_add]; abel
          rw [hA_eq, hB₀_eq, hC_eq']
          exact h1_r2_q3_F1 hp3 hd_eq (by clear * - hW2_4 hW21; omega) (by clear * - hV2_4 hV21; omega) hWV9
            (by clear * - hW2_4; omega) (by clear * - hV2_4; omega)
            (fun x hx => hB₀.1 x (by rw [hB₀_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
            (fun y hy => hC₀.1 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
            (by have hb := congrArg Multiset.card hB₀_eq; have hc := congrArg Multiset.card hC_eq'
                simp only [Multiset.card_cons] at hb hc; clear * - hb hc hcards₀; omega)
            (by have hb := congrArg Multiset.sum hB₀_eq; rw [hB₀.2.1] at hb; simp only [Multiset.sum_cons] at hb; clear * - hb; omega)
            (by have hc := congrArg Multiset.sum hC_eq'; rw [hC₀.2.1] at hc; simp only [Multiset.sum_cons] at hc; clear * - hc; omega)
            (by rcases h1more with hsB1 | hsC2
                · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hsB1; omega, rfl⟩))
                · right; left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hsC2; omega, rfl⟩)))
        · -- Step 4: sB = 0, sC = 1 ⇒ sA ≥ 2
          have hsB0 : sB = 0 := by clear * - h1more; omega
          have hsC1e : sC = 1 := by clear * - h1more hsC1; omega
          have hsA2 : 2 ≤ sA := by
            have hA_cnt : A.count 1 = sA := by
              rw [hA_eq, Multiset.count_cons_of_ne (by clear * - hp3; omega), Multiset.count_cons_of_ne (by decide),
                Multiset.count_cons_of_ne (by decide), Multiset.count_replicate_self]
            clear * - hm1₀ hA_cnt hcntB hcntC hsB0 hsC1e; omega
          -- 2 ∈ C₀ ⇒ F4 (c_leaf = 2 ≤ min(W₂ - 2, sA + 1))
          by_cases h2C : 2 ∈ Lc
          · set C' := ((Lc : Multiset ℕ).erase 2) + Multiset.replicate 1 1
            have hLc2 : 2 ::ₘ ((Lc : Multiset ℕ).erase 2) = (Lc : Multiset ℕ) :=
              Multiset.cons_erase (Multiset.mem_coe.mpr h2C)
            have hC_eq' : C₀ = V₁ ::ₘ V₂ ::ₘ 2 ::ₘ C' := by
              rw [hC₀_eq, hsC1e, ← hLc2]
              simp only [C', ← Multiset.singleton_add]; abel
            rw [hA_eq, hB₀_eq, hC_eq']
            exact h1_r2_q3_F4 hp3 hd_eq (by clear * - hW2_4 hW21; omega) (by clear * - hV2_4 hV21; omega) hWV9
              (by clear * - hV2_4; omega) le_rfl (by clear * - hW2_4; omega) (by clear * - hsA2; omega)
              (fun x hx => hB₀.1 x (by rw [hB₀_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
              (fun y hy => hC₀.1 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
              (by have hb := congrArg Multiset.card hB₀_eq; have hc := congrArg Multiset.card hC_eq'
                  simp only [Multiset.card_cons] at hb hc; clear * - hb hc hcards₀; omega)
              (by have hb := congrArg Multiset.sum hB₀_eq; rw [hB₀.2.1] at hb; simp only [Multiset.sum_cons] at hb; clear * - hb; omega)
              (by have hc := congrArg Multiset.sum hC_eq'; rw [hC₀.2.1] at hc; simp only [Multiset.sum_cons] at hc; clear * - hc; omega)
              (Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩)))))
          · -- 2 ∈ B₀ ⇒ F4_bleaf
            by_cases h2B : 2 ∈ Lb
            · set B' := (Lb : Multiset ℕ).erase 2
              have hLb2 : 2 ::ₘ B' = (Lb : Multiset ℕ) := Multiset.cons_erase (Multiset.mem_coe.mpr h2B)
              have hB_eq' : B₀ = W₁ ::ₘ W₂ ::ₘ 2 ::ₘ B' := by
                rw [hB₀_eq, hsB0, Multiset.replicate_zero, add_zero, ← hLb2]
              have hC_eq' : C₀ = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ (Lc : Multiset ℕ) := by
                rw [hC₀_eq, hsC1e, Multiset.replicate_one]; simp only [← Multiset.singleton_add]; abel
              rw [hA_eq, hB_eq', hC_eq']
              exact h1_r2_q3_F4_bleaf hp4 (by clear * - hsA2; omega) hd_eq
                (by clear * - hW2_4 hW21; omega) (by clear * - hV2_4 hV21; omega) hWV9
                (by clear * - hW2_4; omega) hV2_4
                (fun x hx => hB₀.1 x (by rw [hB_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))))
                (fun y hy => hC₀.1 y (by rw [hC_eq']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
                (by have hb := congrArg Multiset.card hB_eq'; have hc := congrArg Multiset.card hC_eq'
                    simp only [Multiset.card_cons] at hb hc; clear * - hb hc hcards₀; omega)
                (by have hb := congrArg Multiset.sum hB_eq'; rw [hB₀.2.1] at hb; simp only [Multiset.sum_cons] at hb; clear * - hb; omega)
                (by have hc := congrArg Multiset.sum hC_eq'; rw [hC₀.2.1] at hc; simp only [Multiset.sum_cons] at hc; clear * - hc; omega)
            · exact False.elim (q3_no23_sB0_sC1_contra hp3 hsA2 hd_eq hA_eq hB₀ hC₀
                hr2B₀ hr3B₀ hr2C₀ hr3C₀ hcards₀ h1C₀ hW2_4 hW21 hV2_4 hV21
                (hsB0 ▸ hB₀_eq) (hsC1e ▸ hC₀_eq) hLb_p hLc_p h3B h3C h2B h2C hnobt₀ hnobt₀_sw)

-- ============================================================================
-- Section 2B: Complete Proof of H1 (2 ∈ A, p = q = 4) for ALL d ≥ 12
--   via `HasBipartiteDarts` + 4 verified `Fin 10` base maps (`h1_2inA_p4q4`)
-- ============================================================================

/-- Splitting a sorted `≥ 1` list `L` into `replicate o 1 ++ L2` where `L2 = L.filter (2 ≤ ·)`. -/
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

/-- For a sorted `≥ 1` list `L = replicate o 1 ++ L2`, if `t ≤ L2.sum + (w - 1)`,
    then `gcMinK L w t = gcMinK L2 w t` and `maxSum L (gcMinK L w t) = maxSum L2 (gcMinK L2 w t)`. -/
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

/-- General `r_tot = 1` (and zero-1-`M₁`) GC master accepting `1 ≤ x ≤ W₁` lists `Lb, Lc`,
    clamped `d_hi ≤ f₀ + (sA - s₂)`, and arbitrary `(f₀, f₁)` (`{p, q}` in either order!). -/
private lemma h1_r2_gc_master_r1
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC d_hi : ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (_hwv₂ : 3 ≤ w₂ + v₂) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd_hi_lo : f₀ ≤ d_hi) (hd_hi_sA : d_hi ≤ f₀ + (sA - s₂))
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
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hstep : ∀ d0, f₀ ≤ d0 → d0 < d_hi →
      gcMinK Lb W₁ (d0 + 1 - 0) + gcMinK Lc V₁ (d0 + 1 - 0) ≤
      gcMaxK Lb W₁ (d0 - 0) + gcMaxK Lc V₁ (d0 - 0) + 1 := fun d0 hlo hlt =>
    h1_gc_step_of_sp2 hsb hsc hb1 hc1 hble hcle hnot_all_b hnot_all_c hsp2 hW3 hV3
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
  set d₁ := d - d₀ - w₂
  have hd_sum : d₀ + d₁ + w₂ = d := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi hd_hi_sA; omega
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
  have ht₂ : HasMultiTreeEdgeAt w₂ (w₂ ::ₘ 0) (v₂ ::ₘ {c_leaf}) w₂ v₂ := by
    simpa [Multiset.cons_zero] using edgeAt_star_B (d := w₂) (v₁ := v₂) (v₂ := c_leaf) hv₂1 hc_pos hw₂_eq.symm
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
    clear * - hBs hLb_sum hbsum hwb0 hww hw₂_lt hd_sum; omega
  have hcsum₁ : v₁ + (V₂ - v₂) + C₁'.sum = d₁ := by
    have hCs : C₁'.sum = c1.sum + rC := by simp [C₁']
    clear * - hCs hLc_sum hcsum hvc0 hvv hw₂_eq hv₂_lt hd_sum; omega
  have hd₁_ge : f₁ ≤ d₁ := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi hd_hi_sA hd_sum; omega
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
    h1_build_M1_twoEdges hw₁1 hv₁1 (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega)
      hwv₁ hwv₁' hB₁'_pos hC₁'_pos hbsum₁ hcsum₁ (by clear * - hcard₁ hd₁_ge; omega) hok₁
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 2) (s := sA)
    hcard₁ (by simp) (by clear * - hd_eq hd_sum hd₀_lo hd₁_ge hs₂_eq; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + w₁ = W₁ by clear * - hww; omega, show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega, add_zero]
    have hB_eq : b0 + B₁' = (Lb : Multiset ℕ) + Multiset.replicate rB 1 := by
      rw [hLb_sp]; simp only [B₁']; abel
    rw [hB_eq]
  · rw [hfz, show v₀ + v₁ = V₁ by clear * - hvv; omega, show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    have hC_eq : c0 + C₁' + {c_leaf} = c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) := by
      rw [hLc_sp]; simp only [C₁', ← Multiset.singleton_add]; abel
    rw [hC_eq]

/-- Averaging inequality for any sorted ascending list `L`: `k * L.sum ≤ L.length * maxSum L k`. -/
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

/-- Refined lower bound for sorted `≥ 2` lists: `2 * k + min k c3 ≤ maxSum L k`. -/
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

/-- Upper bound on `gcMinK` via `sorted_maxSum_avg` when `t ≤ L2.sum + W - 1`. -/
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

/-- Upper bound on `gcMinK` via `maxSum_ge_2k_add_min_c3` when `t ≤ L2.sum + W - 1`. -/
private lemma gcMinK_le_of_c3 {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hk_le : k ≤ (L.filter (2 ≤ ·)).length)
    (hk_c3 : t ≤ 2 * k + min k ((L.filter (2 ≤ ·)).filter (3 ≤ ·)).length + (W - 1)) :
    gcMinK L W t ≤ k := by
  have heq := gcMinK_eq_filter_ge2 hsort hpos ht
  rw [heq.1]
  set L2 := L.filter (2 ≤ ·)
  have hL2_sort : L2.Pairwise (· ≤ ·) := hsort.filter _
  have hL2_ge2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hms := maxSum_ge_2k_add_min_c3 hL2_sort hL2_ge2 hk_le
  by_contra hlt
  have hsp := (gcMinK_spec (L := L2) (w := W) (t := t) ht).2.2 k (by omega)
  omega

/-- Upper bound on `gcMinK` when `t ≥ L2.sum + W - 1` (using all of `L2` plus `1`s). -/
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

/-- Direct duality between `gcMaxK` and `gcMinK`. -/
private lemma le_gcMaxK_of_gcMinK_le {L : List ℕ} {W t k : ℕ}
    (hW1 : 1 ≤ W) (ht1 : 1 ≤ t) (ht_hi : t ≤ L.sum + (W - 1))
    (hk_le : k ≤ L.length)
    (hmin : gcMinK L W (L.sum + W - t) ≤ L.length - k) :
    k ≤ gcMaxK L W t := by
  have _ := hW1; have _ := ht1; have _ := ht_hi
  unfold gcMaxK
  omega

/-- Strict `gcMaxK` bound from strict `gcMinK` sum bound. -/
private lemma gcMaxK_strict_of_gcMinK_lt {Lb Lc : List ℕ} {W₁ V₁ d_hi target : ℕ}
    (hW1 : 1 ≤ W₁) (hV1 : 1 ≤ V₁) (hd1 : 1 ≤ d_hi)
    (hdb : d_hi ≤ Lb.sum + (W₁ - 1)) (hdc : d_hi ≤ Lc.sum + (V₁ - 1))
    (hsum : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) <
      Lb.length + Lc.length - target) :
    target < gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
  have hkb_le : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) ≤ Lb.length :=
    (gcMinK_spec (L := Lb) (w := W₁) (t := Lb.sum + W₁ - d_hi) (by omega)).1
  have hkc_le : gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) ≤ Lc.length :=
    (gcMinK_spec (L := Lc) (w := V₁) (t := Lc.sum + V₁ - d_hi) (by omega)).1
  have h1 := le_gcMaxK_of_gcMinK_le hW1 hd1 hdb (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self hkb_le])
  have h2 := le_gcMaxK_of_gcMinK_le hV1 hd1 hdc (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self hkc_le])
  omega

/-- `ParBowTie` for `q = 4`: if `3, 3 ∈ B`, `r₃(B) ≥ 3`, `V₁, V₂ ≥ 4`, `1 ∈ C`, and
    `V₁ = 4 ∨ 1 ∈ B ∨ 2 ≤ C.count 1`, then `(p, 4, 2, 1^{sA})` is realizable with zero IVT. -/
private lemma h1_r2_pb_q4 {d p sA V₁ V₂ : ℕ} {B' C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hV1 : 4 ≤ V₁) (hV2 : 4 ≤ V₂)
    (hBp : ∀ x ∈ B', 1 ≤ x) (hCp : ∀ y ∈ C', 1 ≤ y)
    (hB3 : ∃ w ∈ B', 3 ≤ w)
    (hcard : B'.card + C'.card + 5 + sA = d - 3)
    (hbsum : 3 + 3 + B'.sum = d) (hcsum : V₁ + V₂ + 1 + C'.sum = d)
    (hok : V₁ = 4 ∨ 1 ∈ B' ∨ 1 ∈ C') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpb := par_bowtie_r3_realizable (d := d)
    (f₁ := p - 1) (f₂ := 4) (s₁ := sA + 1) (s₂ := 2)
    (k₁ := V₁ - 3) (k₂ := V₂ - 2) (l₁ := 3) (l₂ := 2)
    (B₁ := B') (B₂ := {3, 3}) (C₁' := C') (C₂' := {1})
    (by omega) (by decide) (by omega) le_rfl (by omega) (by omega) (by decide) le_rfl
    hBp (fun x hx => by simp at hx; omega)
    hCp (fun y hy => by simp at hy; subst hy; decide)
    (by clear * - hd_eq hbsum hp4; omega)
    (by clear * - hcsum hbsum hV1 hV2; omega)
    (by clear * - hcard hd_eq hp4; omega)
    (by simp) (by simp) (by simp)
    (by simp; clear * - hbsum; omega)
    (Or.inr ⟨by rcases hok with rfl | hB1 | hC1
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl hB1
                · exact Or.inr (Or.inl hC1),
      by rcases hB3 with ⟨w, hw, hw3⟩; exact ⟨w, hw, by omega, by omega⟩⟩)
    (Or.inr ⟨Or.inr (Multiset.mem_singleton_self 1),
      Or.inl ⟨3, by simp, le_rfl⟩, fun ⟨h1, _⟩ => by omega⟩)
  rcases hpb with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by omega, show sA + 1 + 2 - 3 = sA by omega]
    rw [Multiset.cons_swap 2 4]
  · rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rw [hfz, show V₁ - 3 + 3 = V₁ by omega, show V₂ - 2 + 2 = V₂ by omega]
    simp only [← Multiset.singleton_add]; abel

private lemma maxSum_zero (L : List ℕ) : maxSum L 0 = 0 := by
  unfold maxSum; simp

private lemma maxSum_length (L : List ℕ) : maxSum L L.length = L.sum := by
  unfold maxSum; simp

private lemma minSum_length (L : List ℕ) : minSum L L.length = L.sum := by
  unfold minSum; simp

private lemma multiset_cons_inj {a : ℕ} {s t : Multiset ℕ} (h : a ::ₘ s = a ::ₘ t) : s = t := by
  have := congrArg (·.erase a) h
  simpa using this

private lemma gcMinK_eq_zero_of_le {L : List ℕ} {W t : ℕ} (ht : t ≤ W - 1) :
    gcMinK L W t = 0 := by
  have hsp := gcMinK_spec (L := L) (w := W) (t := t) (le_trans ht (Nat.le_add_left _ _))
  by_contra hne
  have := hsp.2.2 0 (by omega)
  rw [maxSum_zero] at this; omega

private lemma maxGapOk_of_le_add {G lo hi : ℕ} {L : List ℕ}
    (hlo : ∀ x ∈ L, lo ≤ x) (hhi : ∀ x ∈ L, x ≤ hi) (hG : hi ≤ lo + G) :
    maxGapOk G L := fun i h => by
  have h1 := hlo L[i] (List.getElem_mem (by omega))
  have h2 := hhi L[i + 1] (List.getElem_mem h)
  omega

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

private lemma extract_top2_ge3_rem {d : ℕ} {B : Multiset ℕ}
    (hB : Branch d B) (hBr2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) :
    ∃ (W₁ W₂ : ℕ) (B_rem : Multiset ℕ),
      B = W₁ ::ₘ W₂ ::ₘ B_rem ∧ 3 ≤ W₂ ∧ W₂ ≤ W₁ ∧
      (∀ x ∈ B_rem, x ≤ W₂) ∧ (∀ x ∈ B_rem, 1 ≤ x) ∧
      1 ≤ (B_rem.filter (2 ≤ ·)).card := by
  rcases extract_top2_ge3 hB hBr3 with ⟨W₁, W₂, sB, Lb, hW23, hW21, hB_eq, _, hLb_p, _⟩
  refine ⟨W₁, W₂, (Lb : Multiset ℕ) + Multiset.replicate sB 1, hB_eq, hW23, hW21, ?_, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (hLb_p x (Multiset.mem_coe.mp h)).2
    · rw [Multiset.eq_of_mem_replicate h]; omega
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · have := (hLb_p x (Multiset.mem_coe.mp h)).1; omega
    · rw [Multiset.eq_of_mem_replicate h]
  · have hf : (B.filter (2 ≤ ·)).card = 2 + (((Lb : Multiset ℕ) + Multiset.replicate sB 1).filter (2 ≤ ·)).card := by
      rw [hB_eq, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.card_cons, Multiset.card_cons]
      omega
    omega

/-- `ParBowTie` twin of `h1_r2_pb_q4` with `B₂ = {4, 2}` (covers `B = (4, 3, 2^a)`). -/
private lemma h1_r2_pb_q4_42 {d p sA V₁ V₂ : ℕ} {B' C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hV1 : 4 ≤ V₁) (hV2 : 4 ≤ V₂)
    (hBp : ∀ x ∈ B', 1 ≤ x) (hCp : ∀ y ∈ C', 1 ≤ y)
    (hB3 : ∃ w ∈ B', 3 ≤ w)
    (hcard : B'.card + C'.card + 5 + sA = d - 3)
    (hbsum : 4 + 2 + B'.sum = d) (hcsum : V₁ + V₂ + 1 + C'.sum = d)
    (hok : V₁ = 4 ∨ 1 ∈ B' ∨ 1 ∈ C') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 4 ::ₘ 2 ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpb := par_bowtie_r3_realizable (d := d)
    (f₁ := p - 1) (f₂ := 4) (s₁ := sA + 1) (s₂ := 2)
    (k₁ := V₁ - 3) (k₂ := V₂ - 2) (l₁ := 3) (l₂ := 2)
    (B₁ := B') (B₂ := {4, 2}) (C₁' := C') (C₂' := {1})
    (by omega) (by decide) (by omega) le_rfl (by omega) (by omega) (by decide) le_rfl
    hBp (fun x hx => by simp at hx; omega)
    hCp (fun y hy => by simp at hy; subst hy; decide)
    (by clear * - hd_eq hbsum hp4; omega)
    (by clear * - hcsum hbsum hV1 hV2; omega)
    (by clear * - hcard hd_eq hp4; omega)
    (by simp) (by simp) (by simp)
    (by simp; clear * - hbsum; omega)
    (Or.inr ⟨by rcases hok with rfl | hB1 | hC1
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl hB1
                · exact Or.inr (Or.inl hC1),
      by rcases hB3 with ⟨w, hw, hw3⟩; exact ⟨w, hw, by omega, by omega⟩⟩)
    (Or.inr ⟨Or.inr (Multiset.mem_singleton_self 1),
      Or.inl ⟨4, by simp, by decide⟩, fun ⟨h1, _⟩ => by omega⟩)
  rcases hpb with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by omega, show sA + 1 + 2 - 3 = sA by omega]
    rw [Multiset.cons_swap 2 4]
  · rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rw [hfz, show V₁ - 3 + 3 = V₁ by omega, show V₂ - 2 + 2 = V₂ by omega]
    simp only [← Multiset.singleton_add]; abel

/-- `ParBowTie` twin of `h1_r2_pb_q4` when `5 ≤ V₂` (needs only `2 ∈ B'`, not `3 ∈ B'`). -/
private lemma h1_r2_pb_q4_v5 {d p sA V₁ V₂ : ℕ} {B' C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hV1 : 4 ≤ V₁) (hV2 : 5 ≤ V₂)
    (hBp : ∀ x ∈ B', 1 ≤ x) (hCp : ∀ y ∈ C', 1 ≤ y)
    (hB2 : ∃ w ∈ B', 2 ≤ w)
    (hcard : B'.card + C'.card + 5 + sA = d - 3)
    (hbsum : 3 + 3 + B'.sum = d) (hcsum : V₁ + V₂ + 1 + C'.sum = d)
    (hok : V₁ = 4 ∨ 1 ∈ B' ∨ 1 ∈ C') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ B' ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpb := par_bowtie_r3_realizable (d := d)
    (f₁ := p - 1) (f₂ := 4) (s₁ := sA + 1) (s₂ := 2)
    (k₁ := V₁ - 3) (k₂ := V₂ - 2) (l₁ := 3) (l₂ := 2)
    (B₁ := B') (B₂ := {3, 3}) (C₁' := C') (C₂' := {1})
    (by omega) (by decide) (by omega) le_rfl (by omega) (by omega) (by decide) le_rfl
    hBp (fun x hx => by simp at hx; omega)
    hCp (fun y hy => by simp at hy; subst hy; decide)
    (by clear * - hd_eq hbsum hp4; omega)
    (by clear * - hcsum hbsum hV1 hV2; omega)
    (by clear * - hcard hd_eq hp4; omega)
    (by simp) (by simp) (by simp)
    (by simp; clear * - hbsum; omega)
    (Or.inr ⟨by rcases hok with rfl | hB1 | hC1
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl hB1
                · exact Or.inr (Or.inl hC1),
      by rcases hB2 with ⟨w, hw, hw2⟩; exact ⟨w, hw, hw2, by omega⟩⟩)
    (Or.inr ⟨Or.inr (Multiset.mem_singleton_self 1),
      Or.inl ⟨3, by simp, le_rfl⟩, fun ⟨h1, _⟩ => by omega⟩)
  rcases hpb with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by omega, show sA + 1 + 2 - 3 = sA by omega]
    rw [Multiset.cons_swap 2 4]
  · rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rw [hfz, show V₁ - 3 + 3 = V₁ by omega, show V₂ - 2 + 2 = V₂ by omega]
    simp only [← Multiset.singleton_add]; abel

/-- `ParBowTie` for `q = 5, V₁ = 5, V₂ = 5, 1 ∈ C`: `B₂ = {3, 3, 1}, C₂' = {1}, l₁ = 4, l₂ = 2, k₁ = 1, k₂ = 3`. -/
private lemma h1_r2_pb_q5_v5 {d p sA : ℕ} {B' C' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 5 + 2 + sA = d)
    (hBp : ∀ x ∈ B', 1 ≤ x) (hCp : ∀ y ∈ C', 1 ≤ y)
    (hB2 : ∃ w ∈ B', 2 ≤ w)
    (hcard : B'.card + C'.card + 6 + sA = d - 3)
    (hbsum : 3 + 3 + 1 + B'.sum = d) (hcsum : 5 + 5 + 1 + C'.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 5 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 1 ::ₘ B' ∧
      fullCycleType z = 5 ::ₘ 5 ::ₘ 1 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpb := par_bowtie_r3_realizable (d := d)
    (f₁ := p - 1) (f₂ := 5) (s₁ := sA + 1) (s₂ := 2)
    (k₁ := 1) (k₂ := 3) (l₁ := 4) (l₂ := 2)
    (B₁ := B') (B₂ := {3, 3, 1}) (C₁' := C') (C₂' := {1})
    (by omega) (by decide) (by omega) le_rfl le_rfl (by decide) (by decide) le_rfl
    hBp (fun x hx => by simp at hx; omega)
    hCp (fun y hy => by simp at hy; subst hy; decide)
    (by clear * - hd_eq hbsum hp4; omega)
    (by clear * - hcsum hbsum; omega)
    (by clear * - hcard hd_eq hp4; omega)
    (by simp) (by simp) (by simp)
    (by simp; clear * - hbsum; omega)
    (Or.inr ⟨Or.inr (Or.inr rfl), by rcases hB2 with ⟨w, hw, hw2⟩; exact ⟨w, hw, hw2, by omega⟩⟩)
    (Or.inr ⟨Or.inr (Multiset.mem_singleton_self 1),
      Or.inl ⟨3, by simp, le_rfl⟩, fun ⟨h1, _⟩ => by omega⟩)
  rcases hpb with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by omega, show sA + 1 + 2 - 3 = sA by omega]
    rw [Multiset.cons_swap 2 5]
  · rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- Helper: decompose sorted positive `L` into `o` ones and `L2 = L.filter (2 ≤ ·)`. -/
private lemma list_sum_sub_len_filter_ge2 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) :
    ∃ o : ℕ, L.length = o + (L.filter (2 ≤ ·)).length ∧
      L.sum = o + (L.filter (2 ≤ ·)).sum ∧
      2 * (L.filter (2 ≤ ·)).length ≤ (L.filter (2 ≤ ·)).sum := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have h2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have h2sum : 2 * L2.length ≤ L2.sum := by
    have : ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) → 2 * M.length ≤ M.sum := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.length_cons, List.sum_cons, mul_add, mul_one]
        have := hM a List.mem_cons_self
        have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        omega
    exact this L2 h2
  have hlen : L.length = o + L2.length := by
    rw [hsp, List.length_append, List.length_replicate]
  have hsum : L.sum = o + L2.sum := by
    rw [hsp, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  exact ⟨o, hlen, hsum, h2sum⟩

/-- Helper: if `∀ x ∈ L, x ≤ 2` then `L.sum + o = 2 * L.length`. -/
private lemma list_sum_le_two_len_of_no3 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hno3 : ∀ x ∈ L, x ≤ 2) :
    L.sum + (L.length - (L.filter (2 ≤ ·)).length) = 2 * L.length := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have hL2_eq : ∀ x ∈ L2, x = 2 := fun x hx => by
    have h1 := of_decide_eq_true (List.mem_filter.mp hx).2
    have h2 := hno3 x (List.mem_filter.mp hx).1
    omega
  have hL2_sum : L2.sum = 2 * L2.length := by
    have : ∀ M : List ℕ, (∀ x ∈ M, x = 2) → M.sum = 2 * M.length := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
        rw [hM a List.mem_cons_self, ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))]
        omega
    exact this L2 hL2_eq
  have hlen : L.length = o + L2.length := by rw [hsp, List.length_append, List.length_replicate]
  have hsum : L.sum = o + L2.sum := by rw [hsp, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  clear * - hlen hsum hL2_sum; omega

/-- Helper: for `M` with `∀ x ∈ M, 2 ≤ x ∧ x ≤ U`, `M.sum ≤ 2 * M.length + (U - 2) * (M.filter (3 ≤ ·)).length`. -/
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

/-- Helper: if `∀ x ∈ Lb, x ≤ 2` and `∀ y ∈ Lc, y ≤ 2`, then `9 ≤ W₁ + V₁`. -/
private lemma h1_no3_both_ge9 {d f₀ f₁ sA W₁ W₂ V₁ V₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hf6 : 6 ≤ f₀ + f₁) (hd_eq : f₀ + f₁ + 2 + sA = d) (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hno3b : ∀ x ∈ Lb, x ≤ 2) (hno3c : ∀ y ∈ Lc, y ≤ 2)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h3 : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC) :
    9 ≤ W₁ + V₁ := by
  have hb := list_sum_le_two_len_of_no3 hsb hb1 hno3b
  have hc := list_sum_le_two_len_of_no3 hsc hc1 hno3c
  clear * - hf6 hd_eq hW21 hV21 hcard hbsum hcsum hb hc h3
  omega

/-- Helper: strict `gcMinK` from strict averaging inequality. -/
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

/-- Helper: when `t ≤ L2.sum + (W - 1)` and `t - (W - 1) ≤ M` with `1 ≤ M`,
    either `gcMinK L W t < M` or `t < maxSum L M + (W - 1)`. -/
private lemma gcMinK_strict_of_le_M {L : List ℕ} {W t M : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hW3 : 3 ≤ W) (hM1 : 1 ≤ M)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hX : t - (W - 1) ≤ M) :
    gcMinK L W t < M ∨ (gcMinK L W t = M ∧ t < maxSum L M + (W - 1)) := by
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have hge := gcMinK_eq_filter_ge2 hsort hpos ht
  have hb2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hbd := h1_gcMinK_ge2_bound (hsort.filter _) hb2 hW3 ht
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

/-- Helper: for any non-`const+1` sorted list `L` bounded above by `W`, `maxGapOk (W - 2) L`. -/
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

/-- Helper: `maxSum M 1 ≥ x` for any `x ∈ M` when `M` is sorted. -/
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

/-- Helper: `count 1` of a sorted positive list `L` equals `L.length - (L.filter (2 ≤ ·)).length`. -/
private lemma sorted_list_count_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) :
    (L : Multiset ℕ).count 1 = L.length - (L.filter (2 ≤ ·)).length := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  have hl : L.length = o + (L.filter (2 ≤ ·)).length := by
    conv_lhs => rw [hsp]
    rw [List.length_append, List.length_replicate]
  conv_lhs => rw [hsp]
  rw [← Multiset.coe_add, Multiset.count_add]
  have h1 : ((List.replicate o 1 : List ℕ) : Multiset ℕ).count 1 = o := by simp
  have h2 : ((L.filter (fun x => decide (2 ≤ x)) : List ℕ) : Multiset ℕ).count 1 = 0 := by
    rw [Multiset.count_eq_zero, Multiset.mem_coe, List.mem_filter]; intro ⟨_, h⟩; simp at h
  omega

/-- Helper: upper bound on `L.sum` for a sorted list with elements in `[1, U]`. -/
private lemma list_sum_le_mul_sub_ones {L : List ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ U) :
    L.sum + (U - 1) * (L.length - (L.filter (2 ≤ ·)).length) ≤ U * L.length := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  have hM : (L.filter (fun x => decide (2 ≤ x))).sum ≤ U * (L.filter (fun x => decide (2 ≤ x))).length := by
    have : ∀ M : List ℕ, (∀ x ∈ M, x ≤ U) → M.sum ≤ U * M.length := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
        have := hM a List.mem_cons_self
        have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
    exact this _ (fun x hx => hle x (List.mem_filter.mp hx).1)
  have hl : L.length = o + (L.filter (2 ≤ ·)).length := by
    conv_lhs => rw [hsp]; rw [List.length_append, List.length_replicate]
  have hs : L.sum = o + (L.filter (2 ≤ ·)).sum := by
    conv_lhs => rw [hsp]; rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have ho : L.length - (L.filter (2 ≤ ·)).length = o := by omega
  rw [ho]
  have hUm : U * o = o + (U - 1) * o := by
    conv_lhs => rw [show U = 1 + (U - 1) by omega]
    rw [add_mul, one_mul]
  have hUl : U * L.length = U * o + U * (L.filter (2 ≤ ·)).length := by rw [hl, mul_add]
  omega

/-- Helper: if sorted positive `L` has elements `≤ 3` and is not `const+1` with `3`, then `2 ∈ L` and `L.sum + 2*o + 1 ≤ 3*L.length`. -/
private lemma list_sum_le_three_sub_one_of_not_c1 {L : List ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle3 : ∀ x ∈ L, x ≤ 3)
    (hnot_c1 : ¬ (∀ x ∈ L, x = 1 ∨ x = 3)) :
    L.sum + 2 * (L.length - (L.filter (2 ≤ ·)).length) + 1 ≤ 3 * L.length := by
  push Not at hnot_c1
  rcases hnot_c1 with ⟨m, hm, hm1, hm3⟩
  have hm2 : m = 2 := by have := hpos m hm; have := hle3 m hm; omega
  subst hm2
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  have h2_L2 : 2 ∈ L.filter (fun x => decide (2 ≤ x)) := List.mem_filter.mpr ⟨hm, by decide⟩
  have hM : (L.filter (fun x => decide (2 ≤ x))).sum + 1 ≤ 3 * (L.filter (fun x => decide (2 ≤ x))).length := by
    have : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 3) → 2 ∈ M → M.sum + 1 ≤ 3 * M.length := fun M => by
      induction M with
      | nil => intro _ h; simp at h
      | cons a tl ih =>
        intro hM h2m
        simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
        rcases List.mem_cons.mp h2m with rfl | h2tl
        · have htl_ub : ∀ N : List ℕ, (∀ y ∈ N, y ≤ 3) → N.sum ≤ 3 * N.length := fun N => by
            induction N with
            | nil => intro _; simp
            | cons b rt ihr =>
              intro hN; simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
              have := hN b List.mem_cons_self; have := ihr (fun y hy => hN y (List.mem_cons_of_mem _ hy)); omega
          have := htl_ub tl (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
        · have := hM a List.mem_cons_self; have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)) h2tl; omega
    exact this _ (fun x hx => hle3 x (List.mem_filter.mp hx).1) h2_L2
  have hl : L.length = o + (L.filter (2 ≤ ·)).length := by
    conv_lhs => rw [hsp]; rw [List.length_append, List.length_replicate]
  have hs : L.sum = o + (L.filter (2 ≤ ·)).sum := by
    conv_lhs => rw [hsp]; rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  omega

/-- Helper: lower bound on `3+`-part count in `Lb` when `W₁ + V₁ = 7` and `∀ y ∈ Lc, y ≤ 2`. -/
private lemma c3_ge_of_wv7_no3
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ cB cC c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hf6 : 6 ≤ f₀ + f₁) (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : W₁ + V₁ = 7)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁)
    (hc_tot : cB + cC = c_leaf) (hc_pos : 1 ≤ c_leaf) (hc_le2 : c_leaf ≤ 2) (_hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hno3c : ∀ y ∈ Lc, y ≤ 2)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + cB + rB = d) (hcsum : Lc.sum + V₁ + V₂ + cC + rC = d)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + (if c_leaf = 1 then 1 else 0) + rB + rC) :
    (if W₁ = 4 then 2 else 3) ≤ ((Lb.filter (2 ≤ ·)).filter (3 ≤ ·)).length := by
  have hLc_no3 := list_sum_le_two_len_of_no3 hsc hc1 hno3c
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, _⟩
  have hsb_u := list_sum_le_two_add_c3 (M := Lb.filter (fun x => decide (2 ≤ x))) (U := W₁)
    (fun x hx => ⟨of_decide_eq_true (List.mem_filter.mp hx).2, hble x (List.mem_filter.mp hx).1⟩)
  by_cases hW4 : W₁ = 4
  · subst hW4
    simp only [↓reduceIte] at ⊢
    simp only [show (4 : ℕ) - 2 = 2 by decide] at hsb_u
    split_ifs at h3sum with hc1 <;>
      (clear * - hc1 hsb_u hLc_no3 hLb_len hLb_sum hbsum hcsum hcard hf6 hd_eq h3sum hV3 hWV7 hW21 hV21 hc_tot hc_pos hc_le2; omega)
  · have hW3' : W₁ = 3 := by omega
    subst hW3'
    simp only [show ¬ ((3 : ℕ) = 4) by decide, ↓reduceIte] at ⊢
    simp only [show (3 : ℕ) - 2 = 1 by decide, one_mul] at hsb_u
    split_ifs at h3sum with hc1 <;>
      (clear * - hc1 hsb_u hLc_no3 hLb_len hLb_sum hbsum hcsum hcard hf6 hd_eq h3sum hV3 hWV7 hW21 hV21 hc_tot hc_pos hc_le2; omega)

/-- Helper: `lo` + strictness at `f₀ = 7, W₁ = 4, V₁ = 3` when `4 ∈ Lb`. -/
private lemma gcMinK_lo_wv7_f7_of_mem4 {Lb Lc : List ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hleB : 7 ≤ (Lb.filter (2 ≤ ·)).sum + (4 - 1))
    (hleC : 7 ≤ (Lc.filter (2 ≤ ·)).sum + (3 - 1))
    (h4 : ∃ x ∈ Lb, 4 ≤ x) :
    gcMinK Lb 4 7 + gcMinK Lc 3 7 ≤ 7 - 3 ∧
    (gcMinK Lb 4 7 + gcMinK Lc 3 7 = 7 - 3 →
      7 < maxSum Lb (gcMinK Lb 4 7) + (4 - 1) ∨
      7 < maxSum Lc (gcMinK Lc 3 7) + (3 - 1)) := by
  have heqB := gcMinK_eq_filter_ge2 hsb hb1 hleB
  have heqC := gcMinK_eq_filter_ge2 hsc hc1 hleC
  have hc2 : ∀ y ∈ Lc.filter (2 ≤ ·), 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  rcases h4 with ⟨x, hx, hx4⟩
  have hx_f : x ∈ Lb.filter (fun z => decide (2 ≤ z)) := List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩
  have hms1 := maxSum_one_ge_of_mem (hsb.filter (fun z => decide (2 ≤ z))) hx_f
  have hkb_le : gcMinK Lb 4 7 ≤ 1 := by
    rw [heqB.1]
    by_contra hgt
    have := (gcMinK_spec (L := Lb.filter (2 ≤ ·)) (w := 4) (t := 7) hleB).2.2 1 (by omega)
    omega
  have hkc_2 := h1_gcMinK_ge2_bound (hsc.filter _) hc2 (by decide) hleC
  have hkc_le : gcMinK Lc 3 7 ≤ 3 := by
    rw [heqC.1]
    by_cases h0 : gcMinK (Lc.filter (2 ≤ ·)) 3 7 = 0
    · omega
    · have := hkc_2.2.1 (by omega); omega
  refine ⟨by omega, fun heq => ?_⟩
  right
  have hkc_eq : gcMinK Lc 3 7 = 3 := by omega
  have hkc_len : 3 ≤ (Lc.filter (2 ≤ ·)).length := by
    rw [← hkc_eq, heqC.1]; exact (gcMinK_spec (L := Lc.filter (2 ≤ ·)) (w := 3) (t := 7) hleC).1
  have hms := maxSum_ge_two_mul hc2 hkc_len
  rw [heqC.2, ← heqC.1, hkc_eq]; omega

/-- Helper: `lo` + strictness for `W₁ + V₁ = 7`, `7 ≤ f₀` (with `W₁ = 4 → 8 ≤ f₀`). -/
private lemma gcMinK_lo_wv7_ge7 {f₀ W₁ V₁ : ℕ} {Lb Lc : List ℕ}
    (hf7 : 7 ≤ f₀) (hf8_if4 : W₁ = 4 → 8 ≤ f₀)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : W₁ + V₁ = 7)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hleB : f₀ ≤ (Lb.filter (2 ≤ ·)).sum + (W₁ - 1))
    (hleC : f₀ ≤ (Lc.filter (2 ≤ ·)).sum + (V₁ - 1))
    (hc3b : (if W₁ = 4 then 2 else 3) ≤ ((Lb.filter (2 ≤ ·)).filter (3 ≤ ·)).length) :
    gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 ∧
    (gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1)) := by
  have heqB := gcMinK_eq_filter_ge2 hsb hb1 hleB
  have heqC := gcMinK_eq_filter_ge2 hsc hc1 hleC
  have hb2 : ∀ x ∈ Lb.filter (2 ≤ ·), 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hc2 : ∀ y ∈ Lc.filter (2 ≤ ·), 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  set kb_t := if W₁ = 4 then (f₀ - 4) / 2 else (f₀ - 3) / 2
  have hkb_c3 : gcMinK Lb W₁ f₀ ≤ kb_t := by
    by_cases hklen : kb_t ≤ (Lb.filter (2 ≤ ·)).length
    · apply gcMinK_le_of_c3 hsb hb1 hleB hklen
      dsimp only [kb_t]; split_ifs at hc3b ⊢
      · have := hf8_if4 (by assumption); omega
      · omega
    · rw [heqB.1]; have := (gcMinK_spec (L := Lb.filter (2 ≤ ·)) (w := W₁) (t := f₀) hleB).1; omega
  have hkc_2 := h1_gcMinK_ge2_bound (hsc.filter _) hc2 hV3 hleC
  have hkc_le : gcMinK Lc V₁ f₀ ≤ (f₀ - V₁ + 2) / 2 := by
    rw [heqC.1]
    by_cases h0 : gcMinK (Lc.filter (2 ≤ ·)) V₁ f₀ = 0
    · omega
    · have := hkc_2.2.1 (by omega); omega
  have hlo_le : gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 := by
    dsimp only [kb_t] at hkb_c3; split_ifs at hkb_c3 <;> omega
  refine ⟨hlo_le, fun heq => ?_⟩
  by_cases hpar : (W₁ = 4 ∧ f₀ % 2 = 0) ∨ (W₁ = 3 ∧ f₀ % 2 = 1)
  · left
    have hkb_eq : gcMinK Lb W₁ f₀ = kb_t := by
      dsimp only [kb_t] at hkb_c3 ⊢; split_ifs at hkb_c3 ⊢ <;> omega
    have hkb_len : kb_t ≤ (Lb.filter (2 ≤ ·)).length := by
      rw [← hkb_eq, heqB.1]; exact (gcMinK_spec (L := Lb.filter (2 ≤ ·)) (w := W₁) (t := f₀) hleB).1
    have hms := maxSum_ge_2k_add_min_c3 (hsb.filter _) hb2 hkb_len
    rw [heqB.2, ← heqB.1, hkb_eq]
    dsimp only [kb_t] at hms ⊢; split_ifs at hc3b hms ⊢
    · have := hf8_if4 (by assumption); omega
    · omega
  · right
    have hkc_eq : gcMinK Lc V₁ f₀ = (f₀ - V₁ + 2) / 2 := by
      dsimp only [kb_t] at hkb_c3; split_ifs at hkb_c3 <;> omega
    have hkc_len : (f₀ - V₁ + 2) / 2 ≤ (Lc.filter (2 ≤ ·)).length := by
      rw [← hkc_eq, heqC.1]; exact (gcMinK_spec (L := Lc.filter (2 ≤ ·)) (w := V₁) (t := f₀) hleC).1
    have hms := maxSum_ge_two_mul hc2 hkc_len
    rw [heqC.2, ← heqC.1, hkc_eq]
    omega

/-- Helper: at `f₀ = 7, q ≤ 7, W₁ = 4, V₁ = 3, ∀ y ∈ Lc, y ≤ 2`, we cannot have `∀ x ∈ Lb, x ≤ 3`. -/
private lemma not_le3_of_wv7_no3_f7
    {d q sA W₁ W₂ V₁ V₂ cB cC c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hq7 : q ≤ 7) (hd_eq : 7 + q + 2 + sA = d)
    (hW4 : W₁ = 4) (hV3 : V₁ = 3) (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁)
    (hc_tot : cB + cC = c_leaf) (hc_pos : 1 ≤ c_leaf) (hc_le2 : c_leaf ≤ 2) (hr_le1 : rB + rC ≤ 1)
    (hc1_r1 : c_leaf = 1 → q = 7 → rB + rC = 1) (hc2_q4 : c_leaf = 2 → q = 4)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hno4b : ∀ x ∈ Lb, x ≤ 3) (hno3c : ∀ y ∈ Lc, y ≤ 2)
    (hcard : Lb.length + Lc.length + rB + rC = 7 + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + cB + rB = d) (hcsum : Lc.sum + V₁ + V₂ + cC + rC = d)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + (if c_leaf = 1 then 1 else 0) + rB + rC) :
    False := by
  have hb3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsb hb1 hno4b
  have hc2 := list_sum_le_two_len_of_no3 hsc hc1 hno3c
  split_ifs at h3sum with hc1' <;>
    (clear * - hc1' hb3 hc2 hq7 hd_eq hW4 hV3 hW21 hV21 hc_tot hc_pos hc_le2 hr_le1 hc1_r1 hc2_q4 hcard hbsum hcsum h3sum; omega)

/-- Helper: unconditional `hi` + `hright_ok` at `f₀ = q` (valid for ALL `d ≥ 12`, `4 ≤ q ≤ p`, `5 ≤ p`). -/
private lemma h1_r2_gc_super_hi_q
    {d p q sA W₁ W₂ V₁ V₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hd_eq : q + p + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_tot : rB + rC = 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (_h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC) :
    let d_hi := min (q + sA) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    q ≤ d_hi ∧
    q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = q - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (q < d_hi ∧ q - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) := by
  intro d_hi
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, hLb2_sum⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, hLc2_sum⟩
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  have hLb_s2 : Lb.length + 1 ≤ Lb.sum := by clear * - hLb_len hLb_sum hLb2_sum hb_ge2; omega
  have hLc_s2 : Lc.length + 1 ≤ Lc.sum := by clear * - hLc_len hLc_sum hLc2_sum hc_ge2; omega
  have hq_le_b : q ≤ Lb.sum + (W₁ - 1) := by
    clear * - hd_eq hqp hW21 hbsum hLb_s2 hb_ge2 hLb_len hr_tot hW3; omega
  have hq_le_c : q ≤ Lc.sum + (V₁ - 1) := by
    clear * - hd_eq hqp hV21 hcsum hLc_s2 hc_ge2 hLc_len hr_tot hV3; omega
  have hd_hi_lo : q ≤ d_hi := by
    simp only [d_hi, le_min_iff]; exact ⟨Nat.le_add_right _ _, hq_le_b, hq_le_c⟩
  have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hlen_tot : Lb.length + Lc.length = q + p - 7 := by clear * - hcard hr_tot hq4 hp5; omega
  set tbp := Lb.sum + W₁ - d_hi
  set tcp := Lc.sum + V₁ - d_hi
  have htbp_def : tbp + d_hi = Lb.sum + W₁ := by clear * - hd_hi_b hW3; omega
  have htcp_def : tcp + d_hi = Lc.sum + V₁ := by clear * - hd_hi_c hV3; omega
  have htbp_hi : tbp ≤ Lb.sum + (W₁ - 1) := by clear * - hd_hi_lo hq4 hd_hi_b hW3; omega
  have htcp_hi : tcp ≤ Lc.sum + (V₁ - 1) := by clear * - hd_hi_lo hq4 hd_hi_c hV3; omega
  have hkb_le_len : gcMinK Lb W₁ tbp ≤ Lb.length := (gcMinK_spec htbp_hi).1
  have hkc_le_len : gcMinK Lc V₁ tcp ≤ Lc.length := (gcMinK_spec htcp_hi).1
  by_cases hcase_b : d_hi = Lb.sum + (W₁ - 1)
  · have htbp_1 : tbp = 1 := by clear * - hcase_b hW3; omega
    have hkb0 : gcMinK Lb W₁ tbp = 0 := gcMinK_eq_zero_of_le (by clear * - htbp_1 hW3; omega)
    have hkc_le : gcMinK Lc V₁ tcp ≤ p - 4 := by
      have htcp_eq : tcp = W₂ + rB - V₂ - rC := by clear * - hcase_b hd_hi_c hbsum hcsum hW3 hV3; omega
      by_cases htcp_leV : tcp ≤ V₁ - 1
      · rw [gcMinK_eq_zero_of_le htcp_leV]; exact Nat.zero_le _
      · by_cases hgt : Lc2.sum + (V₁ - 1) < tcp
        · have h1 := gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hgt) htcp_hi
          change gcMinK Lc V₁ tcp ≤ Lc2.length + (tcp - (Lc2.sum + (V₁ - 1))) at h1
          clear * - h1 hgt htcp_def hLc_len hLc_sum hlen_tot hd_hi_lo hb_ge2 hLb_len hV3 hq4 hp5
          omega
        · have hle2 : tcp ≤ Lc2.sum + (V₁ - 1) := by omega
          by_cases hlen_sm : Lc2.length ≤ p - 4
          · have h1 := (gcMinK_spec (L := Lc2) (w := V₁) (t := tcp) hle2).1
            rw [(gcMinK_eq_filter_ge2 hsc hc1 hle2).1]
            change gcMinK Lc2 V₁ tcp ≤ p - 4; omega
          · by_cases hX_sm : tcp - (V₁ - 1) ≤ p - 4
            · have h1 := gcMinK_strict_of_le_M hsc hc1 hV3 (by omega) hle2 hX_sm
              rcases h1 with hlt | ⟨heq, _⟩ <;> omega
            · apply gcMinK_le_of_avg hsc hc1 hle2 (by change p - 4 ≤ Lc2.length; omega)
              change Lc2.length * (tcp - (V₁ - 1)) ≤ (p - 4) * Lc2.sum
              have h2W : 2 * W₂ + 2 + rB ≤ d := by clear * - hbsum hW21 hLb_s2 hb_ge2 hLb_len; omega
              have hLc_bound : Lc2.length + oC ≤ 2 * (p - 4) := by
                clear * - hLc_len hlen_tot hqp hb_ge2 hLb_len hq4 hp5; omega
              have hLc2_lb : Lc2.sum + V₁ + V₂ + 1 + rC + oC = d := by clear * - hLc_sum hcsum; omega
              have hX_lb : (p - 4) + 1 ≤ tcp - (V₁ - 1) := by clear * - hX_sm hp5; omega
              have h2X : 2 * (tcp - (V₁ - 1)) ≤ Lc2.sum + oC := by
                clear * - htcp_eq htcp_leV h2W hLc2_lb hr_tot hV3 hV23; omega
              exact mul_le_mul_of_avg_gap hX_lb hLc_bound h2X
    have hmax_b : gcMaxK Lb W₁ d_hi = Lb.length := by
      change Lb.length - gcMinK Lb W₁ tbp = _; rw [hkb0, Nat.sub_zero]
    have hhi : q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
      have hmc : Lc.length - (p - 4) ≤ gcMaxK Lc V₁ d_hi := by
        change Lc.length - (p - 4) ≤ Lc.length - gcMinK Lc V₁ tcp; omega
      rw [hmax_b]; clear * - hmc hlen_tot hkc_le_len hq4 hp5; omega
    refine ⟨hd_hi_lo, hhi, fun _ => Or.inl ?_⟩
    rw [hmax_b, minSum_length, hcase_b]; clear * - hW3; omega
  · by_cases hcase_c : d_hi = Lc.sum + (V₁ - 1)
    · have htcp_1 : tcp = 1 := by clear * - hcase_c hV3; omega
      have hkc0 : gcMinK Lc V₁ tcp = 0 := gcMinK_eq_zero_of_le (by clear * - htcp_1 hV3; omega)
      have hkb_le : gcMinK Lb W₁ tbp ≤ p - 4 := by
        have htbp_eq : tbp = V₂ + 2 + rC - W₂ - rB := by clear * - hcase_c hd_hi_b hbsum hcsum hW3 hV3; omega
        by_cases htbp_leW : tbp ≤ W₁ - 1
        · rw [gcMinK_eq_zero_of_le htbp_leW]; exact Nat.zero_le _
        · by_cases hgt : Lb2.sum + (W₁ - 1) < tbp
          · have h1 := gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hgt) htbp_hi
            change gcMinK Lb W₁ tbp ≤ Lb2.length + (tbp - (Lb2.sum + (W₁ - 1))) at h1
            clear * - h1 hgt htbp_def hLb_len hLb_sum hlen_tot hd_hi_lo hc_ge2 hLc_len hW3 hq4 hp5
            omega
          · have hle2 : tbp ≤ Lb2.sum + (W₁ - 1) := by omega
            by_cases hlen_sm : Lb2.length ≤ p - 4
            · have h1 := (gcMinK_spec (L := Lb2) (w := W₁) (t := tbp) hle2).1
              rw [(gcMinK_eq_filter_ge2 hsb hb1 hle2).1]
              change gcMinK Lb2 W₁ tbp ≤ p - 4; omega
            · by_cases hX_sm : tbp - (W₁ - 1) ≤ p - 4
              · have h1 := gcMinK_strict_of_le_M hsb hb1 hW3 (by omega) hle2 hX_sm
                rcases h1 with hlt | ⟨heq, _⟩ <;> omega
              · apply gcMinK_le_of_avg hsb hb1 hle2 (by change p - 4 ≤ Lb2.length; omega)
                change Lb2.length * (tbp - (W₁ - 1)) ≤ (p - 4) * Lb2.sum
                have h2V : 2 * V₂ + 3 + rC ≤ d := by clear * - hcsum hV21 hLc_s2 hc_ge2 hLc_len; omega
                have hLb_bound : Lb2.length + oB ≤ 2 * (p - 4) := by
                  clear * - hLb_len hlen_tot hqp hc_ge2 hLc_len hq4 hp5; omega
                have hLb2_lb : Lb2.sum + W₁ + W₂ + rB + oB = d := by clear * - hLb_sum hbsum; omega
                have hX_lb : (p - 4) + 1 ≤ tbp - (W₁ - 1) := by clear * - hX_sm hp5; omega
                have h2X : 2 * (tbp - (W₁ - 1)) ≤ Lb2.sum + oB := by
                  clear * - htbp_eq htbp_leW h2V hLb2_lb hr_tot hW3 hW23; omega
                exact mul_le_mul_of_avg_gap hX_lb hLb_bound h2X
      have hmax_c : gcMaxK Lc V₁ d_hi = Lc.length := by
        change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc0, Nat.sub_zero]
      have hhi : q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
        have hmb : Lb.length - (p - 4) ≤ gcMaxK Lb W₁ d_hi := by
          change Lb.length - (p - 4) ≤ Lb.length - gcMinK Lb W₁ tbp; omega
        rw [hmax_c]; clear * - hmb hlen_tot hkb_le_len hq4 hp5; omega
      refine ⟨hd_hi_lo, hhi, fun _ => Or.inr (Or.inl ?_)⟩
      rw [hmax_c, minSum_length, hcase_c]; clear * - hV3; omega
    · have hcase_sA : d_hi = q + sA := by
        have := min_choice (q + sA) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
        rcases this with h | h
        · exact h
        · exfalso; rcases min_choice (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)) with h1 | h2
          · exact hcase_b (h.trans h1)
          · exact hcase_c (h.trans h2)
      have htbp_eq : tbp + W₂ + rB = p + 2 := by clear * - hcase_sA hbsum hd_eq hd_hi_b hW3; omega
      have htcp_eq : tcp + V₂ + rC = p + 1 := by clear * - hcase_sA hcsum hd_eq hd_hi_c hV3; omega
      by_cases hgtB : Lb2.sum + (W₁ - 1) < tbp
      · have h1 := gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hgtB) htbp_hi
        change gcMinK Lb W₁ tbp ≤ Lb2.length + (tbp - (Lb2.sum + (W₁ - 1))) at h1
        have hstrict : gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp < p - 4 := by
          clear * - h1 hgtB htbp_def hkc_le_len hLb_len hLb_sum hlen_tot hd_hi_lo hW3 hq4 hp5; omega
        have hlt := gcMaxK_strict_of_gcMinK_lt (target := q - 3) (by omega) (by omega) (by omega) hd_hi_b hd_hi_c
          (by change gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp < Lb.length + Lc.length - (q - 3)
              clear * - hstrict hlen_tot hq4 hp5; omega)
        exact ⟨hd_hi_lo, le_of_lt hlt, fun heq => by omega⟩
      · by_cases hgtC : Lc2.sum + (V₁ - 1) < tcp
        · have h1 := gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hgtC) htcp_hi
          change gcMinK Lc V₁ tcp ≤ Lc2.length + (tcp - (Lc2.sum + (V₁ - 1))) at h1
          have hstrict : gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp < p - 4 := by
            clear * - h1 hgtC htcp_def hkb_le_len hLc_len hLc_sum hlen_tot hd_hi_lo hV3 hq4 hp5; omega
          have hlt := gcMaxK_strict_of_gcMinK_lt (target := q - 3) (by omega) (by omega) (by omega) hd_hi_b hd_hi_c
            (by change gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp < Lb.length + Lc.length - (q - 3)
                clear * - hstrict hlen_tot hq4 hp5; omega)
          exact ⟨hd_hi_lo, le_of_lt hlt, fun heq => by omega⟩
        · have htbp2 : tbp ≤ Lb2.sum + (W₁ - 1) := by omega
          have htcp2 : tcp ≤ Lc2.sum + (V₁ - 1) := by omega
          have heqB := gcMinK_eq_filter_ge2 hsb hb1 htbp2
          have heqC := gcMinK_eq_filter_ge2 hsc hc1 htcp2
          have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
          have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
          have hbdB := h1_gcMinK_ge2_bound (hsb.filter _) hb2 hW3 htbp2
          have hbdC := h1_gcMinK_ge2_bound (hsc.filter _) hc2 hV3 htcp2
          set kb' := gcMinK Lb2 W₁ tbp
          set kc' := gcMinK Lc2 V₁ tcp
          have hsum_le : kb' + kc' ≤ p - 4 := by
            by_cases hb0 : kb' = 0 <;> by_cases hc0 : kc' = 0
            · clear * - hb0 hc0 hp5; omega
            · have h2 := hbdC.2.1 (by omega)
              clear * - hb0 h2 htcp_eq hV3 hV23 hp5; omega
            · have h1 := hbdB.2.1 (by omega)
              clear * - hc0 h1 htbp_eq hW3 hW23 hp5; omega
            · have h1 := hbdB.2.1 (by omega)
              have h2 := hbdC.2.1 (by omega)
              clear * - h1 h2 htbp_eq htcp_eq hWV7 hW23 hV23 hr_tot hW3 hV3; omega
          have hmax_b : gcMaxK Lb W₁ d_hi = Lb.length - kb' := by
            change Lb.length - gcMinK Lb W₁ tbp = _; rw [heqB.1]
          have hmax_c : gcMaxK Lc V₁ d_hi = Lc.length - kc' := by
            change Lc.length - gcMinK Lc V₁ tcp = _; rw [heqC.1]
          have hhi : q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
            rw [hmax_b, hmax_c]
            have h1 := (gcMinK_spec (L := Lb2) (w := W₁) (t := tbp) htbp2).1
            have h2 := (gcMinK_spec (L := Lc2) (w := V₁) (t := tcp) htcp2).1
            clear * - hsum_le hlen_tot h1 h2 hLb_len hLc_len hq4 hp5; omega
          refine ⟨hd_hi_lo, hhi, ?_⟩
          intro heq
          rw [hmax_b, hmax_c] at heq ⊢
          have hkeq : kb' + kc' = p - 4 := by
            have h1 := (gcMinK_spec (L := Lb2) (w := W₁) (t := tbp) htbp2).1
            have h2 := (gcMinK_spec (L := Lc2) (w := V₁) (t := tcp) htcp2).1
            clear * - heq hlen_tot h1 h2 hLb_len hLc_len hq4 hp5; omega
          by_contra hno
          have hble_t : d_hi ≤ minSum Lb (Lb.length - kb') + 1 := by
            by_contra hlt; exact hno (Or.inl (by omega))
          have hcle_t : d_hi ≤ minSum Lc (Lc.length - kc') + 1 := by
            by_contra hlt; exact hno (Or.inr (Or.inl (by omega)))
          have h1 := (gcMinK_spec (L := Lb2) (w := W₁) (t := tbp) htbp2).1
          have h2 := (gcMinK_spec (L := Lc2) (w := V₁) (t := tcp) htcp2).1
          have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - kb') (Nat.sub_le _ _)
          have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc') (Nat.sub_le _ _)
          rw [show Lb.length - (Lb.length - kb') = kb' by clear * - h1 hLb_len; omega] at hcb
          rw [show Lc.length - (Lc.length - kc') = kc' by clear * - h2 hLc_len; omega] at hcc
          have h2b : 2 * kb' ≤ maxSum Lb kb' := by
            have hm : maxSum Lb kb' = maxSum Lb2 kb' := by
              dsimp only [kb']; conv_lhs => rw [← heqB.1]
              exact heqB.2
            rw [hm]; exact maxSum_ge_two_mul hb2 h1
          have h2c : 2 * kc' ≤ maxSum Lc kc' := by
            have hm : maxSum Lc kc' = maxSum Lc2 kc' := by
              dsimp only [kc']; conv_lhs => rw [← heqC.1]
              exact heqC.2
            rw [hm]; exact maxSum_ge_two_mul hc2 h2
          clear * - hble_t hcle_t hcb hcc h2b h2c htbp_def htcp_def htbp_eq htcp_eq hkeq hWV7 hW23 hV23 hr_tot hW3 hV3
          omega

/-- Helper: unconditional `lo` + `hleft_ok` at `f₀ = q` (zero exceptions for `q ≥ 8`). -/
private lemma h1_r2_gc_super_lo_q
    {d p q sA W₁ W₂ V₁ V₂ rB rC d_hi : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hd_eq : q + p + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (_hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_tot : rB + rC = 1) (hrC_sA : rC = 1 → 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (hq_b : q ≤ Lb.sum + (W₁ - 1)) (hq_c : q ≤ Lc.sum + (V₁ - 1))
    (hnot_q4 : ¬ (q = 4 ∧ W₁ ≤ 4 ∧ V₁ ≤ 4))
    (hnot_43_q56 : ¬ ((q = 5 ∨ q = 6) ∧ W₁ + V₁ = 7 ∧ ((∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2))))
    (hnot_43_q7 : ¬ (q = 7 ∧ W₁ + V₁ = 7 ∧ ((W₁ = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨ (V₁ = 4 ∧ ∀ x ∈ Lb, x ≤ 2))))
    (hnot_53_q45 : ¬ ((q = 4 ∨ q = 5) ∧ W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2))
    (hnot_35_q45 : ¬ ((q = 4 ∨ q = 5) ∧ V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb, x ≤ 2))
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC) :
    gcMinK Lb W₁ q + gcMinK Lc V₁ q ≤ q - 3 ∧
    (gcMinK Lb W₁ q + gcMinK Lc V₁ q = q - 3 →
      q < maxSum Lb (gcMinK Lb W₁ q) + (W₁ - 1) ∨
      q < maxSum Lc (gcMinK Lc V₁ q) + (V₁ - 1) ∨
      (q < d_hi ∧ gcMinK Lb W₁ (q + 1) + gcMinK Lc V₁ (q + 1) ≤ q - 3)) := by
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, hLb2_sum⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, hLc2_sum⟩
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  have hlen_tot : Lb.length + Lc.length = q + p - 7 := by clear * - hcard hr_tot hq4 hp5; omega
  have hLb2_eq : Lb2.sum + oB + W₁ + W₂ + rB = d := by clear * - hLb_sum hbsum; omega
  have hLc2_eq : Lc2.sum + oC + V₁ + V₂ + 1 + rC = d := by clear * - hLc_sum hcsum; omega
  have hrC_le_sA : rC ≤ sA := by
    by_cases h : rC = 1
    · have := hrC_sA h; omega
    · omega
  by_cases hgtB : Lb2.sum + (W₁ - 1) < q <;> by_cases hgtC : Lc2.sum + (V₁ - 1) < q
  · have h1 := gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hgtB) hq_b
    have h2 := gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hgtC) hq_c
    change gcMinK Lb W₁ q ≤ Lb2.length + (q - (Lb2.sum + (W₁ - 1))) at h1
    change gcMinK Lc V₁ q ≤ Lc2.length + (q - (Lc2.sum + (V₁ - 1))) at h2
    have h2WV : 2 * (W₂ + V₂) ≤ d + 5 + sA := by
      clear * - hLb2_eq hLc2_eq hLb2_sum hLc2_sum hb_ge2 hc_ge2 hLb_len hLc_len hlen_tot hd_eq hW21 hV21 hr_tot
      omega
    have hstrict : gcMinK Lb W₁ q + gcMinK Lc V₁ q < q - 3 := by
      clear * - h1 h2 hgtB hgtC h2WV hLb2_eq hLc2_eq hLb_len hLc_len hlen_tot hd_eq hqp hr_tot hW3 hV3 hq4
      omega
    exact ⟨le_of_lt hstrict, fun heq => by omega⟩
  · have hleC : q ≤ Lc2.sum + (V₁ - 1) := by omega
    have h1 := gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hgtB) hq_b
    change gcMinK Lb W₁ q ≤ Lb2.length + (q - (Lb2.sum + (W₁ - 1))) at h1
    set MB := (Lb2.sum - Lb2.length) + W₁ - 4
    have hMB_1 : W₁ - 3 ≤ MB := by clear * - hLb2_sum hb_ge2 hW3; omega
    have hMB_2 : MB + W₂ + rB = Lc.length + 5 + sA := by
      clear * - hLb2_eq hLb_len hLc_len hlen_tot hd_eq hW3 hLb2_sum hb_ge2 hr_tot; omega
    have h2MB : Lc.length + 2 + sA ≤ 2 * MB + rB := by clear * - hMB_1 hMB_2 hW21 hW3; omega
    have hMB_pos : 1 ≤ MB := by clear * - h2MB hc_ge2 hLc_len hr_tot; omega
    have hC_res : gcMinK Lc V₁ q < MB ∨ (gcMinK Lc V₁ q = MB ∧ q < maxSum Lc MB + (V₁ - 1)) := by
      by_cases hX_sm : q - (V₁ - 1) ≤ MB
      · exact gcMinK_strict_of_le_M hsc hc1 hV3 hMB_pos hleC hX_sm
      · by_cases hlen_sm : Lc2.length ≤ MB
        · have hsp := gcMinK_spec (L := Lc2) (w := V₁) (t := q) hleC
          have heqC := gcMinK_eq_filter_ge2 hsc hc1 hleC
          by_cases hlen_lt : Lc2.length < MB
          · left; rw [heqC.1]; change gcMinK Lc2 V₁ q < MB; omega
          · by_cases hq_lt : q < Lc2.sum + (V₁ - 1)
            · by_cases heqk : gcMinK Lc V₁ q = MB
              · right; refine ⟨heqk, ?_⟩
                have hm : maxSum Lc MB = maxSum Lc2 MB := by
                  conv_lhs => rw [← heqk]
                  rw [heqC.2, ← heqC.1, heqk]
                rw [hm, show MB = Lc2.length by omega, maxSum_length]; exact hq_lt
              · left; rw [heqC.1] at heqk ⊢; change gcMinK Lc2 V₁ q < MB; change gcMinK Lc2 V₁ q ≠ MB at heqk; omega
            · exfalso
              have hq_eq : q = Lc2.sum + (V₁ - 1) := by omega
              clear * - hq_eq hlen_sm hlen_lt h2MB hLc_len hLc2_eq hLc2_sum hd_eq hqp hV21 hr_tot hMB_pos hV3
              omega
        · apply gcMinK_strict_of_avg hsc hc1 hleC (by change MB ≤ Lc2.length; omega)
          change Lc2.length * (q - (V₁ - 1)) < MB * Lc2.sum
          have h2q : 2 * q + 2 + sA ≤ d := by clear * - hd_eq hqp; omega
          have hX_ge : MB + 1 ≤ q - (V₁ - 1) := by omega
          have hLc_ub : Lc2.length + oC + 1 ≤ 2 * MB := by clear * - h2MB hLc_len hr_tot; omega
          have hLc2_lb : 2 * (q - (V₁ - 1)) ≤ Lc2.sum + oC + 1 := by
            clear * - h2q hLc2_eq hV3 hV21 hX_ge hMB_pos hrC_le_sA; omega
          exact mul_lt_mul_of_avg_gap hMB_pos hX_ge hLc_ub hLc2_lb
    rcases hC_res with hlt | ⟨heq, hstrict⟩
    · have hlt' : gcMinK Lb W₁ q + gcMinK Lc V₁ q < q - 3 := by
        clear * - h1 hlt hgtB hLb2_sum hb_ge2 hW3; omega
      exact ⟨le_of_lt hlt', fun h => by omega⟩
    · refine ⟨by clear * - h1 heq hgtB hLb2_sum hb_ge2 hW3; omega, fun _ => Or.inr (Or.inl ?_)⟩
      rw [heq]; exact hstrict
  · have hleB : q ≤ Lb2.sum + (W₁ - 1) := by omega
    have h2 := gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hgtC) hq_c
    change gcMinK Lc V₁ q ≤ Lc2.length + (q - (Lc2.sum + (V₁ - 1))) at h2
    set MC := (Lc2.sum - Lc2.length) + V₁ - 4
    have hMC_1 : V₁ - 3 ≤ MC := by clear * - hLc2_sum hc_ge2 hV3; omega
    have hMC_2 : MC + V₂ + rC = Lb.length + 4 + sA := by
      clear * - hLc2_eq hLb_len hLc_len hlen_tot hd_eq hV3 hLc2_sum hc_ge2 hr_tot; omega
    have h2MC : Lb.length + 1 + sA ≤ 2 * MC + rC := by clear * - hMC_1 hMC_2 hV21 hV3; omega
    have hMC_pos : 1 ≤ MC := by
      clear * - h2MC hb_ge2 hLb_len hrC_le_sA; omega
    have hB_res : gcMinK Lb W₁ q < MC ∨ (gcMinK Lb W₁ q = MC ∧ q < maxSum Lb MC + (W₁ - 1)) := by
      by_cases hX_sm : q - (W₁ - 1) ≤ MC
      · exact gcMinK_strict_of_le_M hsb hb1 hW3 hMC_pos hleB hX_sm
      · by_cases hlen_sm : Lb2.length ≤ MC
        · have hsp := gcMinK_spec (L := Lb2) (w := W₁) (t := q) hleB
          have heqB := gcMinK_eq_filter_ge2 hsb hb1 hleB
          by_cases hlen_lt : Lb2.length < MC
          · left; rw [heqB.1]; change gcMinK Lb2 W₁ q < MC; omega
          · by_cases hq_lt : q < Lb2.sum + (W₁ - 1)
            · by_cases heqk : gcMinK Lb W₁ q = MC
              · right; refine ⟨heqk, ?_⟩
                have hm : maxSum Lb MC = maxSum Lb2 MC := by
                  conv_lhs => rw [← heqk]
                  rw [heqB.2, ← heqB.1, heqk]
                rw [hm, show MC = Lb2.length by omega, maxSum_length]; exact hq_lt
              · left; rw [heqB.1] at heqk ⊢; change gcMinK Lb2 W₁ q < MC; change gcMinK Lb2 W₁ q ≠ MC at heqk; omega
            · exfalso
              have hq_eq : q = Lb2.sum + (W₁ - 1) := by omega
              clear * - hq_eq hlen_sm hlen_lt h2MC hLb_len hLb2_eq hLb2_sum hd_eq hqp hW21 hr_tot hMC_pos hW3
              omega
        · apply gcMinK_strict_of_avg hsb hb1 hleB (by change MC ≤ Lb2.length; omega)
          change Lb2.length * (q - (W₁ - 1)) < MC * Lb2.sum
          have h2q : 2 * q + 2 + sA ≤ d := by clear * - hd_eq hqp; omega
          have hX_ge : MC + 1 ≤ q - (W₁ - 1) := by omega
          have hLb_ub : Lb2.length + oB + 1 ≤ 2 * MC := by clear * - h2MC hLb_len hrC_le_sA; omega
          have hLb2_lb : 2 * (q - (W₁ - 1)) ≤ Lb2.sum + oB + 1 := by
            clear * - h2q hLb2_eq hW3 hW21 hX_ge hMC_pos hr_tot; omega
          exact mul_lt_mul_of_avg_gap hMC_pos hX_ge hLb_ub hLb2_lb
    rcases hB_res with hlt | ⟨heq, hstrict⟩
    · have hlt' : gcMinK Lb W₁ q + gcMinK Lc V₁ q < q - 3 := by
        clear * - h2 hlt hgtC hLc2_sum hc_ge2 hV3; omega
      exact ⟨le_of_lt hlt', fun h => by omega⟩
    · refine ⟨by clear * - h2 heq hgtC hLc2_sum hc_ge2 hV3; omega, fun _ => Or.inl ?_⟩
      rw [heq]; exact hstrict
  · have hleB : q ≤ Lb2.sum + (W₁ - 1) := by omega
    have hleC : q ≤ Lc2.sum + (V₁ - 1) := by omega
    have heqB := gcMinK_eq_filter_ge2 hsb hb1 hleB
    have heqC := gcMinK_eq_filter_ge2 hsc hc1 hleC
    have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
    by_cases h9 : 9 ≤ W₁ + V₁ + (if ∃ x ∈ Lb2, 3 ≤ x then 1 else 0) + (if ∃ y ∈ Lc2, 3 ≤ y then 1 else 0)
    · have hf45 : (q = 4 ∨ q = 5) →
          ¬ (W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc2, y ≤ 2) ∧ ¬ (V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb2, x ≤ 2) := fun hq =>
        ⟨fun ⟨h1, h2, hall⟩ => hnot_53_q45 ⟨hq, h1, h2, fun y hy => by
            by_cases hy2 : 2 ≤ y
            · exact hall y (List.mem_filter.mpr ⟨hy, decide_eq_true hy2⟩)
            · omega⟩,
         fun ⟨h1, h2, hall⟩ => hnot_35_q45 ⟨hq, h1, h2, fun x hx => by
            by_cases hx2 : 2 ≤ x
            · exact hall x (List.mem_filter.mpr ⟨hx, decide_eq_true hx2⟩)
            · omega⟩⟩
      have hlo := h1_r2_gc_alg_lo_le hq4 hW3 hV3 (hsb.filter _) (hsc.filter _) hb2 hc2 hleB hleC
        (fun hq => by by_contra hno; push Not at hno; exact hnot_q4 ⟨hq, by omega, by omega⟩) h9 hf45
      refine ⟨by rw [heqB.1, heqC.1]; exact hlo, fun heq => ?_⟩
      rw [heqB.2, heqC.2]
      rw [heqB.1, heqC.1] at heq
      exact (h1_r2_gc_alg_lo_strict hq4 hW3 hV3 (hsb.filter _) (hsc.filter _) hb2 hc2 hleB hleC h9 hf45 heq).imp
        id Or.inl
    · have hWV7' : W₁ + V₁ = 7 := by
        by_contra hne
        have hge8 : 8 ≤ W₁ + V₁ := by omega
        by_cases h3b : ∃ x ∈ Lb2, 3 ≤ x
        · simp [h3b] at h9; omega
        · by_cases h3c : ∃ y ∈ Lc2, 3 ≤ y
          · simp [h3c] at h9; omega
          · push Not at h3b h3c
            have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
              by_cases h2x : 2 ≤ x
              · have := h3b x (List.mem_filter.mpr ⟨hx, decide_eq_true h2x⟩); omega
              · omega
            have hno3c : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
              by_cases h2y : 2 ≤ y
              · have := h3c y (List.mem_filter.mpr ⟨hy, decide_eq_true h2y⟩); omega
              · omega
            have := h1_no3_both_ge9 (by omega) hd_eq hW21 hV21 hsb hsc hb1 hc1 hno3b hno3c hcard hbsum hcsum h3sum
            omega
      have hq7 : 7 ≤ q := by
        by_contra hlt; push Not at hlt
        by_cases hq4' : q = 4
        · exact hnot_q4 ⟨hq4', by omega, by omega⟩
        · have hq56 : q = 5 ∨ q = 6 := by omega
          by_cases h3b : ∃ x ∈ Lb2, 3 ≤ x
          · have hno3c : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
              by_contra hgt; push Not at hgt
              have h3c : ∃ y ∈ Lc2, 3 ≤ y := ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩, by omega⟩
              simp [h3b, h3c] at h9; omega
            exact hnot_43_q56 ⟨hq56, hWV7', Or.inr hno3c⟩
          · have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
              by_contra hgt; push Not at hgt
              exact h3b ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩, by omega⟩
            exact hnot_43_q56 ⟨hq56, hWV7', Or.inl hno3b⟩
      by_cases h3b : ∃ x ∈ Lb2, 3 ≤ x
      · have hno3c : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
          by_contra hgt; push Not at hgt
          have h3c : ∃ y ∈ Lc2, 3 ≤ y := ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩, by omega⟩
          simp [h3b, h3c] at h9; omega
        have hc3b := c3_ge_of_wv7_no3 (f₀ := q) (f₁ := p) (cB := 0) (cC := 1) (c_leaf := 1) (by omega) hd_eq
          hW3 hV3 hWV7' hW21 hV21 rfl le_rfl (by decide) (by omega)
          hsb hsc hb1 hc1 hble hno3c hcard (by clear * - hbsum; omega) hcsum (by simpa using h3sum)
        have hres := gcMinK_lo_wv7_ge7 hq7 (fun hW4 => by
          by_contra hlt; exact hnot_43_q7 ⟨by omega, hWV7', Or.inl ⟨hW4, hno3c⟩⟩)
          hW3 hV3 hWV7' hsb hsc hb1 hc1 hleB hleC hc3b
        exact ⟨hres.1, fun heq => (hres.2 heq).imp id Or.inl⟩
      · have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
          by_contra hgt; push Not at hgt
          exact h3b ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩, by omega⟩
        have hc3c := c3_ge_of_wv7_no3 (f₀ := q) (f₁ := p) (cB := 1) (cC := 0) (c_leaf := 1) (rB := rC) (rC := rB)
          (by omega) hd_eq hV3 hW3 (by omega) hV21 hW21 rfl le_rfl (by decide) (by omega)
          hsc hsb hc1 hb1 hcle hno3b (by clear * - hcard; omega) hcsum (by clear * - hbsum; omega)
          (by simpa [add_comm, add_left_comm, add_assoc] using h3sum)
        have hres := gcMinK_lo_wv7_ge7 hq7 (fun hV4 => by
          by_contra hlt; exact hnot_43_q7 ⟨by omega, hWV7', Or.inr ⟨hV4, hno3b⟩⟩)
          hV3 hW3 (by omega) hsc hsb hc1 hb1 hleC hleB hc3c
        refine ⟨by clear * - hres; omega, fun heq => ?_⟩
        rcases hres.2 (by omega) with hC | hB
        · exact Or.inr (Or.inl hC)
        · exact Or.inl hB

/-- Helper: `f₀ = p` corner wrapper for `h1_r2_gc_master_r1` when `W₁ ≤ 5, V₁ ≤ 4`. -/
private lemma h1_r2_gc_super_p_corner
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC d_hi : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hq4 : 4 ≤ q) (hs₂_le : s₂ ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (hwv₂ : 3 ≤ w₂ + v₂) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd_hi_lo : p ≤ d_hi) (hd_hi_sA : d_hi ≤ p + (sA - s₂))
    (hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1)) (hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1))
    (hhi_tbp : Lb.sum + W₁ - d_hi ≤ W₁ - 1 ∨
      (rB + rC = 0 ∧ Lb.sum + W₁ - d_hi ≤ W₁ + 1 ∧ 1 ≤ (Lb.filter (2 ≤ ·)).length))
    (hhi_tcp : Lc.sum + V₁ - d_hi ≤ V₁ - 1 ∨
      (5 ≤ q ∧ Lc.sum + V₁ - d_hi ≤ V₁ + 1 ∧ 1 ≤ (Lc.filter (2 ≤ ·)).length))
    (hhi_both : (Lb.sum + W₁ - d_hi ≤ W₁ - 2) ∨ (Lc.sum + V₁ - d_hi ≤ V₁ - 2) ∨
      (Lb.sum + W₁ - d_hi ≤ W₁ - 1 ∧ Lc.sum + V₁ - d_hi ≤ V₁ - 1 ∧ p - 2 ≤ Lb.length + Lc.length))
    (hlo_ok : gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 ∧
      (gcMinK Lb W₁ p + gcMinK Lc V₁ p = p - 3 →
        p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1) ∨
        p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1) ∨
        (p < d_hi ∧ gcMinK Lb W₁ (p + 1) + gcMinK Lc V₁ (p + 1) ≤ p - 3))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkb_bd : (Lb.sum + W₁ - d_hi ≤ W₁ - 1 → gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) = 0) ∧
      (Lb.sum + W₁ - d_hi ≤ W₁ + 1 → 1 ≤ (Lb.filter (2 ≤ ·)).length → gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) ≤ 1) := by
    refine ⟨fun hle => gcMinK_eq_zero_of_le hle, fun hle hb2 => ?_⟩
    rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, _, _, hLb2_sum⟩
    have ht2 : Lb.sum + W₁ - d_hi ≤ (Lb.filter (2 ≤ ·)).sum + (W₁ - 1) := by clear * - hle hLb2_sum hb2 hW3; omega
    apply gcMinK_le_of_c3 hsb hb1 ht2 hb2; clear * - hle hW3; omega
  have hkc_bd : (Lc.sum + V₁ - d_hi ≤ V₁ - 1 → gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) = 0) ∧
      (Lc.sum + V₁ - d_hi ≤ V₁ + 1 → 1 ≤ (Lc.filter (2 ≤ ·)).length → gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) ≤ 1) := by
    refine ⟨fun hle => gcMinK_eq_zero_of_le hle, fun hle hc2 => ?_⟩
    rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, _, _, hLc2_sum⟩
    have ht2 : Lc.sum + V₁ - d_hi ≤ (Lc.filter (2 ≤ ·)).sum + (V₁ - 1) := by clear * - hle hLc2_sum hc2 hV3; omega
    apply gcMinK_le_of_c3 hsc hc1 ht2 hc2; clear * - hle hV3; omega
  have hhi_cond : p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
    change p - 3 ≤ (Lb.length - gcMinK Lb W₁ (Lb.sum + W₁ - d_hi)) + (Lc.length - gcMinK Lc V₁ (Lc.sum + V₁ - d_hi))
    rcases hhi_tbp with h1 | ⟨hr0, h1, hb2⟩ <;> rcases hhi_tcp with h2 | ⟨hq5, h2, hc2⟩
    · have hkb := hkb_bd.1 h1; have hkc := hkc_bd.1 h2
      clear * - hkb hkc hcard hr_le1 hq4 hp5; omega
    · have hkb := hkb_bd.1 h1; have hkc := hkc_bd.2 h2 hc2
      have hcl := List.length_filter_le (fun y => decide (2 ≤ y)) Lc
      clear * - hkb hkc hc2 hcl hcard hr_le1 hq5 hp5; omega
    · have hkb := hkb_bd.2 h1 hb2; have hkc := hkc_bd.1 h2
      have hbl := List.length_filter_le (fun x => decide (2 ≤ x)) Lb
      clear * - hkb hkc hb2 hbl hcard hr0 hq4 hp5; omega
    · have hkb := hkb_bd.2 h1 hb2; have hkc := hkc_bd.2 h2 hc2
      have hbl := List.length_filter_le (fun x => decide (2 ≤ x)) Lb
      have hcl := List.length_filter_le (fun y => decide (2 ≤ y)) Lc
      clear * - hkb hkc hb2 hc2 hbl hcl hcard hr0 hq5 hp5; omega
  have hright_ok : gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = p - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨ minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (p < d_hi ∧ p - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1)) := by
    intro heq
    rcases hhi_both with hb0 | hc0 | ⟨hb1', hc1', hlen⟩
    · left
      have h0 := hkb_bd.1 (by clear * - hb0 hW3; omega)
      have hmax : gcMaxK Lb W₁ d_hi = Lb.length := by change Lb.length - gcMinK Lb W₁ _ = _; rw [h0, Nat.sub_zero]
      rw [hmax, minSum_length]; clear * - hb0 hd_hi_b hW3; omega
    · right; left
      have h0 := hkc_bd.1 (by clear * - hc0 hV3; omega)
      have hmax : gcMaxK Lc V₁ d_hi = Lc.length := by change Lc.length - gcMinK Lc V₁ _ = _; rw [h0, Nat.sub_zero]
      rw [hmax, minSum_length]; clear * - hc0 hd_hi_c hV3; omega
    · exfalso
      have h0b := hkb_bd.1 hb1'
      have h0c := hkc_bd.1 hc1'
      have hmb : gcMaxK Lb W₁ d_hi = Lb.length := by change Lb.length - gcMinK Lb W₁ _ = _; rw [h0b, Nat.sub_zero]
      have hmc : gcMaxK Lc V₁ d_hi = Lc.length := by change Lc.length - gcMinK Lc V₁ _ = _; rw [h0c, Nat.sub_zero]
      rw [hmb, hmc] at heq; clear * - heq hlen hp5; omega
  exact h1_r2_gc_master_r1 (by omega) (by omega) hs₂_le hd_eq hw₂_eq hs₂_eq hw₂1 hw₂_lt hv₂1 hv₂_lt
    hc_pos hwv₂ hwv₁' hW3 hV3 hWV7 hsb hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c
    hsp2 hcard hbsum hcsum hm1_ok hd_hi_lo hd_hi_sA hd_hi_b hd_hi_c hlo_ok.1 hhi_cond hlo_ok.2 hright_ok

/-- Helper: `lo` + `hleft_ok` at `f₀ = p` when `W₁ ≤ 5, V₁ ≤ 4, W₁ + V₁ ≥ 7`. -/
private lemma h1_r2_gc_super_lo_p_small
    {d p q sA W₁ W₂ V₁ V₂ c_leaf rB rC d_hi : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hq4 : 4 ≤ q) (hq7 : q ≤ 7) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (_hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hc_pos : 1 ≤ c_leaf) (hc_le2 : c_leaf ≤ 2) (hr_le1 : rB + rC ≤ 1)
    (hc1_r1 : W₁ + V₁ = 7 → c_leaf = 1 → q = 7 → rB + rC = 1)
    (hc2_q4 : W₁ + V₁ = 7 → c_leaf = 2 → q = 4)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hp_b : p ≤ Lb.sum + (W₁ - 1)) (hp_c : p ≤ Lc.sum + (V₁ - 1))
    (hgtB_ok : (Lb.filter (2 ≤ ·)).sum + (W₁ - 1) < p →
      gcMinK Lc V₁ p ≤ (Lb.sum - Lb.length) + W₁ - 4 ∧
      (gcMinK Lc V₁ p = (Lb.sum - Lb.length) + W₁ - 4 → p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1)))
    (hgtC_ok : (Lc.filter (2 ≤ ·)).sum + (V₁ - 1) < p →
      gcMinK Lb W₁ p ≤ (Lc.sum - Lc.length) + V₁ - 4 ∧
      (gcMinK Lb W₁ p = (Lc.sum - Lc.length) + V₁ - 4 → p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1)))
    (hp_small_ok : p = 5 → W₁ = 4 ∧ V₁ = 4 ∧ ((∃ x ∈ Lb, 3 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y)))
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + (if c_leaf = 1 then 1 else 0) + rB + rC)
    (hp6_ok : p = 6 → W₁ + V₁ = 7 →
      ((∃ x ∈ Lb, 3 ≤ x) ∧ (∃ y ∈ Lc, 3 ≤ y)) ∨
      ((∃ x ∈ Lb, 4 ≤ x) ∧ W₁ = 4) ∨ ((∃ y ∈ Lc, 4 ≤ y) ∧ V₁ = 4)) :
    gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 ∧
    (gcMinK Lb W₁ p + gcMinK Lc V₁ p = p - 3 →
      p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1) ∨
      (p < d_hi ∧ gcMinK Lb W₁ (p + 1) + gcMinK Lc V₁ (p + 1) ≤ p - 3)) := by
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, hLb2_sum⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, hLc2_sum⟩
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  by_cases hgtB : Lb2.sum + (W₁ - 1) < p
  · have h1 := gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hgtB) hp_b
    change gcMinK Lb W₁ p ≤ Lb2.length + (p - (Lb2.sum + (W₁ - 1))) at h1
    obtain ⟨h2_le, h2_st⟩ := hgtB_ok hgtB
    have hdiffB : Lb2.sum - Lb2.length = Lb.sum - Lb.length := by clear * - hLb_len hLb_sum; omega
    have hle_sum : gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 := by
      clear * - h1 h2_le hdiffB hgtB hLb2_sum hb_ge2 hW3; omega
    refine ⟨hle_sum, fun heq => Or.inr (Or.inl (h2_st (by clear * - heq h1 h2_le hdiffB hgtB hLb2_sum hb_ge2 hW3; omega)))⟩
  · by_cases hgtC : Lc2.sum + (V₁ - 1) < p
    · have h2 := gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hgtC) hp_c
      change gcMinK Lc V₁ p ≤ Lc2.length + (p - (Lc2.sum + (V₁ - 1))) at h2
      obtain ⟨h1_le, h1_st⟩ := hgtC_ok hgtC
      have hdiffC : Lc2.sum - Lc2.length = Lc.sum - Lc.length := by clear * - hLc_len hLc_sum; omega
      have hle_sum : gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 := by
        clear * - h2 h1_le hdiffC hgtC hLc2_sum hc_ge2 hV3; omega
      refine ⟨hle_sum, fun heq => Or.inl (h1_st (by clear * - heq h2 h1_le hdiffC hgtC hLc2_sum hc_ge2 hV3; omega))⟩
    · have hleB : p ≤ Lb2.sum + (W₁ - 1) := by omega
      have hleC : p ≤ Lc2.sum + (V₁ - 1) := by omega
      have heqB := gcMinK_eq_filter_ge2 hsb hb1 hleB
      have heqC := gcMinK_eq_filter_ge2 hsc hc1 hleC
      have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
      by_cases h9 : 9 ≤ W₁ + V₁ + (if ∃ x ∈ Lb2, 3 ≤ x then 1 else 0) + (if ∃ y ∈ Lc2, 3 ≤ y then 1 else 0)
      · have hf45 : (p = 4 ∨ p = 5) →
            ¬ (W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc2, y ≤ 2) ∧ ¬ (V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb2, x ≤ 2) := fun hp => by
          have hp5' : p = 5 := by omega
          have ⟨hW4, hV4, _⟩ := hp_small_ok hp5'
          exact ⟨fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩
        have hlo := h1_r2_gc_alg_lo_le (by omega) hW3 hV3 (hsb.filter _) (hsc.filter _) hb2 hc2 hleB hleC
          (fun hp4 => by omega) h9 hf45
        refine ⟨by rw [heqB.1, heqC.1]; exact hlo, fun heq => ?_⟩
        rw [heqB.2, heqC.2]
        rw [heqB.1, heqC.1] at heq
        exact (h1_r2_gc_alg_lo_strict (by omega) hW3 hV3 (hsb.filter _) (hsc.filter _) hb2 hc2 hleB hleC h9 hf45 heq).imp
          id Or.inl
      · have hp6 : 6 ≤ p := by
          by_contra hlt; have hp5' : p = 5 := by omega
          have ⟨hW4, hV4, h3⟩ := hp_small_ok hp5'
          rcases h3 with ⟨x, hx, hx3⟩ | ⟨y, hy, hy3⟩
          · have : ∃ x ∈ Lb2, 3 ≤ x := ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩, hx3⟩
            simp [this, hW4, hV4] at h9
          · have : ∃ y ∈ Lc2, 3 ≤ y := ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩, hy3⟩
            simp [this, hW4, hV4] at h9
        have hWV7' : W₁ + V₁ = 7 := by
          by_contra hne
          have hge8 : 8 ≤ W₁ + V₁ := by omega
          by_cases h3b : ∃ x ∈ Lb2, 3 ≤ x
          · simp [h3b] at h9; omega
          · by_cases h3c : ∃ y ∈ Lc2, 3 ≤ y
            · simp [h3c] at h9; omega
            · push Not at h3b h3c
              have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
                by_cases h2x : 2 ≤ x
                · have := h3b x (List.mem_filter.mpr ⟨hx, decide_eq_true h2x⟩); omega
                · omega
              have hno3c : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
                by_cases h2y : 2 ≤ y
                · have := h3c y (List.mem_filter.mpr ⟨hy, decide_eq_true h2y⟩); omega
                · omega
              have hWV8 : W₁ + V₁ ≤ 8 := by by_contra hgt; exact h9 (by clear * - hgt; omega)
              have hb := list_sum_le_two_len_of_no3 hsb hb1 hno3b
              have hc := list_sum_le_two_len_of_no3 hsc hc1 hno3c
              change Lb.sum + (Lb.length - Lb2.length) = 2 * Lb.length at hb
              change Lc.sum + (Lc.length - Lc2.length) = 2 * Lc.length at hc
              split_ifs at h3sum with hc1' <;>
                (clear * - hc1' hWV8 hd_eq hp5 hq4 hW21 hV21 hcard hbsum hcsum hb hc h3sum hge8 hW3 hV3 hc_pos hc_le2 hr_le1; omega)
        by_cases hp6' : p = 6
        · subst hp6'
          rcases hp6_ok rfl hWV7' with ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩ | ⟨⟨x, hx, hx4⟩, hW4⟩ | ⟨⟨y, hy, hy4⟩, hV4⟩
          · exfalso
            have h3b : ∃ x ∈ Lb2, 3 ≤ x := ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩, hx3⟩
            have h3c : ∃ y ∈ Lc2, 3 ≤ y := ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩, hy3⟩
            simp [h3b, h3c, hWV7'] at h9
          · have hV3' : V₁ = 3 := by omega
            subst hW4; subst hV3'
            have hx_f : x ∈ Lb2 := List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩
            have hms1 : x ≤ maxSum Lb2 1 := maxSum_one_ge_of_mem (hsb.filter _) hx_f
            have hkb1 : gcMinK Lb 4 6 = 1 := by
              rw [heqB.1]
              have hsp := gcMinK_spec (L := Lb2) (w := 4) (t := 6) hleB
              have hle1 : gcMinK Lb2 4 6 ≤ 1 := by
                by_contra hgt; push Not at hgt
                have hlt := hsp.2.2 1 (by omega)
                omega
              have hpos : 0 < gcMinK Lb2 4 6 := by
                by_contra h0; push Not at h0
                have h0' : gcMinK Lb2 4 6 = 0 := by omega
                rw [h0', maxSum_zero] at hsp; omega
              change gcMinK Lb2 4 6 = 1; omega
            have hkc2 : gcMinK Lc 3 6 ≤ 2 := by
              have hbd := h1_gcMinK_ge2_bound (L := Lc2) (hsc.filter _) hc2 (by decide) hleC
              rw [heqC.1]; change gcMinK Lc2 3 6 ≤ 2
              by_cases h0 : gcMinK Lc2 3 6 = 0
              · omega
              · have := hbd.2.1 (by omega); omega
            refine ⟨by omega, fun _ => Or.inl ?_⟩
            have hm_eq : maxSum Lb (gcMinK Lb 4 6) = maxSum Lb2 1 := by rw [heqB.2, ← heqB.1, hkb1]
            rw [hm_eq]; omega
          · have hW3' : W₁ = 3 := by omega
            subst hV4; subst hW3'
            have hy_f : y ∈ Lc2 := List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩
            have hms1 : y ≤ maxSum Lc2 1 := maxSum_one_ge_of_mem (hsc.filter _) hy_f
            have hkc1 : gcMinK Lc 4 6 = 1 := by
              rw [heqC.1]
              have hsp := gcMinK_spec (L := Lc2) (w := 4) (t := 6) hleC
              have hle1 : gcMinK Lc2 4 6 ≤ 1 := by
                by_contra hgt; push Not at hgt
                have hlt := hsp.2.2 1 (by omega)
                omega
              have hpos : 0 < gcMinK Lc2 4 6 := by
                by_contra h0; push Not at h0
                have h0' : gcMinK Lc2 4 6 = 0 := by omega
                rw [h0', maxSum_zero] at hsp; omega
              change gcMinK Lc2 4 6 = 1; omega
            have hkb2 : gcMinK Lb 3 6 ≤ 2 := by
              have hbd := h1_gcMinK_ge2_bound (L := Lb2) (hsb.filter _) hb2 (by decide) hleB
              rw [heqB.1]; change gcMinK Lb2 3 6 ≤ 2
              by_cases h0 : gcMinK Lb2 3 6 = 0
              · omega
              · have := hbd.2.1 (by omega); omega
            refine ⟨by omega, fun _ => Or.inr (Or.inl ?_)⟩
            have hm_eq : maxSum Lc (gcMinK Lc 4 6) = maxSum Lc2 1 := by rw [heqC.2, ← heqC.1, hkc1]
            rw [hm_eq]; omega
        · have hp7 : 7 ≤ p := by omega
          by_cases h3b : ∃ x ∈ Lb2, 3 ≤ x
          · have hno3c : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
              by_contra hgt; push Not at hgt
              have h3c : ∃ y ∈ Lc2, 3 ≤ y := ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (by omega)⟩, by omega⟩
              simp [h3b, h3c] at h9; omega
            by_cases h74 : p = 7 ∧ W₁ = 4
            · rcases h74 with ⟨rfl, hW4⟩
              have hV3' : V₁ = 3 := by omega
              subst hW4; subst hV3'
              have h4 : ∃ x ∈ Lb, 4 ≤ x := by
                by_contra hno4; push Not at hno4
                exact not_le3_of_wv7_no3_f7 (cB := 0) (cC := c_leaf) hq7 hd_eq rfl rfl hW21 hV21
                  (zero_add _) hc_pos hc_le2 hr_le1 (hc1_r1 rfl) (hc2_q4 rfl)
                  hsb hsc hb1 hc1 (fun x hx => by have := hno4 x hx; omega) hno3c
                  hcard (by clear * - hbsum; omega) hcsum h3sum
              have hres := gcMinK_lo_wv7_f7_of_mem4 hsb hsc hb1 hc1 hleB hleC h4
              exact ⟨hres.1, fun heq => (hres.2 heq).imp id Or.inl⟩
            · have hc3b := c3_ge_of_wv7_no3 (f₀ := p) (f₁ := q) (cB := 0) (cC := c_leaf) (by omega) hd_eq
                hW3 hV3 hWV7' hW21 hV21 (zero_add _) hc_pos hc_le2 hr_le1
                hsb hsc hb1 hc1 hble hno3c hcard (by clear * - hbsum; omega) hcsum h3sum
              have hres := gcMinK_lo_wv7_ge7 hp7 (fun hW4 => by omega)
                hW3 hV3 hWV7' hsb hsc hb1 hc1 hleB hleC hc3b
              exact ⟨hres.1, fun heq => (hres.2 heq).imp id Or.inl⟩
          · have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
              by_contra hgt; push Not at hgt
              exact h3b ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩, by omega⟩
            by_cases h74 : p = 7 ∧ V₁ = 4
            · rcases h74 with ⟨rfl, hV4⟩
              have hW3' : W₁ = 3 := by omega
              subst hV4; subst hW3'
              have h4 : ∃ y ∈ Lc, 4 ≤ y := by
                by_contra hno4; push Not at hno4
                exact not_le3_of_wv7_no3_f7 (cB := c_leaf) (cC := 0) (rB := rC) (rC := rB)
                  hq7 hd_eq rfl rfl hV21 hW21
                  (add_zero _) hc_pos hc_le2 (by omega) (fun h1 h2 => by have := hc1_r1 rfl h1 h2; omega) (hc2_q4 rfl)
                  hsc hsb hc1 hb1 (fun y hy => by have := hno4 y hy; omega) hno3b
                  (by clear * - hcard; omega) hcsum (by clear * - hbsum; omega)
                  (by simpa [add_comm, add_left_comm, add_assoc] using h3sum)
              have hres := gcMinK_lo_wv7_f7_of_mem4 hsc hsb hc1 hb1 hleC hleB h4
              refine ⟨by clear * - hres; omega, fun heq => ?_⟩
              rcases hres.2 (by omega) with hC | hB
              · exact Or.inr (Or.inl hC)
              · exact Or.inl hB
            · have hc3c := c3_ge_of_wv7_no3 (f₀ := p) (f₁ := q) (cB := c_leaf) (cC := 0) (rB := rC) (rC := rB)
                (by omega) hd_eq hV3 hW3 (by omega) hV21 hW21 (add_zero _) hc_pos hc_le2 (by omega)
                hsc hsb hc1 hb1 hcle hno3b (by clear * - hcard; omega) hcsum (by clear * - hbsum; omega)
                (by simpa [add_comm, add_left_comm, add_assoc] using h3sum)
              have hres := gcMinK_lo_wv7_ge7 hp7 (fun hV4 => by omega)
                hV3 hW3 (by omega) hsc hsb hc1 hb1 hleC hleB hc3c
              refine ⟨by clear * - hres; omega, fun heq => ?_⟩
              rcases hres.2 (by omega) with hC | hB
              · exact Or.inr (Or.inl hC)
              · exact Or.inl hB

/-- Helper: `corner53` subcase `C.count 1 = 0 ∧ W₂ = 3` (swap B/C, `rB = rC = 0`). -/
private lemma h1_2inA_sbc2_corner53_sw33 {d p q sA : ℕ} {B C B_rem C_rem : Multiset ℕ}
    (hq45 : q = 4 ∨ q = 5) (hp6 : 6 ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hB_eq : B = 5 ::ₘ 3 ::ₘ B_rem) (hC_eq : C = 3 ::ₘ 3 ::ₘ C_rem)
    (hB_le : ∀ x ∈ B_rem, x ≤ 3) (hB_ge2 : 1 ≤ (B_rem.filter (2 ≤ ·)).card)
    (hC_pos : ∀ y ∈ C_rem, 1 ≤ y) (hC_le2 : ∀ y ∈ C_rem, y ≤ 2) (h2_Crem : 2 ∈ C_rem)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hC0 : C.count 1 = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsA1 : 1 ≤ sA := by by_contra h0; have := (hsA0 (by clear * - h0; omega)).2; clear * - this hC0; omega
  have h1_Brem : 1 ∈ B_rem := by
    have : B.count 1 = B_rem.count 1 := by
      rw [hB_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide)]
    exact Multiset.count_pos.mp (by clear * - this hsBC hC0; omega)
  set B_rem1 := B_rem.erase 1
  have hB_rem_eq : 1 ::ₘ B_rem1 = B_rem := Multiset.cons_erase h1_Brem
  rcases exists_sorted_list C_rem with ⟨Lb', hLb'_eq, hsb'⟩
  rcases exists_sorted_list B_rem1 with ⟨Lc', hLc'_eq, hsc'⟩
  have hC_L' : C = 3 ::ₘ 3 ::ₘ ((Lb' : Multiset ℕ) + Multiset.replicate 0 1) := by
    rw [hC_eq, hLb'_eq, Multiset.replicate_zero, add_zero]
  have hB_L' : B = 5 ::ₘ 3 ::ₘ (1 ::ₘ ((Lc' : Multiset ℕ) + Multiset.replicate 0 1)) := by
    rw [hB_eq, ← hB_rem_eq, hLc'_eq, Multiset.replicate_zero, add_zero]
  have hb1' : ∀ x ∈ Lb', 1 ≤ x := fun x hx => hC_pos x (by rw [← hLb'_eq]; exact Multiset.mem_coe.mpr hx)
  have hble2' : ∀ x ∈ Lb', x ≤ 2 := fun x hx => hC_le2 x (by rw [← hLb'_eq]; exact Multiset.mem_coe.mpr hx)
  have hc1' : ∀ y ∈ Lc', 1 ≤ y := fun y hy =>
    hB.1 y (by rw [hB_L']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have hcle' : ∀ y ∈ Lc', y ≤ 3 := fun y hy =>
    hB_le y (by rw [← hB_rem_eq]; exact Multiset.mem_cons_of_mem (by rw [← hLc'_eq]; exact Multiset.mem_coe.mpr hy))
  have h1_Lc' : 1 ∈ Lc' := by
    have hcB : B.count 1 = (Lc' : Multiset ℕ).count 1 + 1 := by
      rw [hB_L', Multiset.replicate_zero, add_zero, Multiset.count_cons_of_ne (by decide),
        Multiset.count_cons_of_ne (by decide), Multiset.count_cons_self]
    exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - hcB hsBC hC0; omega))
  have hgb' : maxGapOk (3 - 2) Lb' := maxGapOk_of_le_add hb1' hble2' (by decide)
  have hgc' : maxGapOk (5 - 2) Lc' := maxGapOk_of_le_add hc1' hcle' (by decide)
  have hcs_b' : C.card = Lb'.length + 2 ∧ C.sum = Lb'.sum + 6 := by
    rw [hC_L']; simp only [Multiset.replicate_zero, add_zero, Multiset.card_cons, Multiset.coe_card,
      Multiset.sum_cons, Multiset.sum_coe]; exact ⟨trivial, by clear * -; omega⟩
  have hcs_c' : B.card = Lc'.length + 3 ∧ B.sum = Lc'.sum + 9 := by
    rw [hB_L']; simp only [Multiset.replicate_zero, add_zero, Multiset.card_cons, Multiset.coe_card,
      Multiset.sum_cons, Multiset.sum_coe]; exact ⟨trivial, by clear * -; omega⟩
  have h2_Lb' : 2 ∈ Lb' := Multiset.mem_coe.mp (by rw [hLb'_eq]; exact h2_Crem)
  have hb'_ne : 1 ≤ (Lb'.filter (2 ≤ ·)).length :=
    List.length_pos_iff_exists_mem.mpr ⟨2, List.mem_filter.mpr ⟨h2_Lb', by decide⟩⟩
  have hc'_ne : 1 ≤ (Lc'.filter (2 ≤ ·)).length := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B_rem.filter (2 ≤ ·)).card by clear * - hB_ge2; omega)) with ⟨z, hz⟩
    have hz_m := (Multiset.mem_filter.mp hz).1
    have hz2 := (Multiset.mem_filter.mp hz).2
    have hz1 : z ∈ B_rem1 := (Multiset.mem_erase_of_ne (by clear * - hz2; omega)).mpr hz_m
    exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr
      ⟨Multiset.mem_coe.mp (by rw [hLc'_eq]; exact hz1), decide_eq_true hz2⟩⟩
  have hcard' : Lb'.length + Lc'.length + 0 + 0 = p + q - 6 := by
    clear * - hcard_tot hd_eq hcs_b' hcs_c' hp6 hq45; omega
  have hbsum' : Lb'.sum + 3 + 3 + 0 = d := by have := hcs_b'.2; rw [hC.2.1] at this; clear * - this; omega
  have hcsum' : Lc'.sum + 5 + 3 + 1 + 0 = d := by have := hcs_c'.2; rw [hB.2.1] at this; clear * - this; omega
  have hlo_p := h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := q) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 3) (c_leaf := 1) (rB := 0) (rC := 0) (d_hi := p + sA)
    (by clear * - hp6; omega) (by clear * - hq45; omega) (by clear * - hq45; omega) hd_eq
    (by decide) (by decide) (by decide) (by decide) le_rfl (by decide) (by decide)
    le_rfl (by decide) (by decide) (fun h => by clear * - h; omega) (fun h => by clear * - h; omega)
    hsb' hsc' hb1' hc1' (fun x hx => le_trans (hble2' x hx) (by decide)) (fun y hy => le_trans (hcle' y hy) (by decide))
    hb'_ne hc'_ne hcard' hbsum' hcsum'
    (by clear * - hbsum' hd_eq hq45; omega) (by clear * - hcsum' hd_eq hq45; omega)
    (fun hgtB => by
      exfalso
      have hLb2_eq : Lb'.filter (fun x => decide (2 ≤ x)) = Lb' :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (by
          have hx1 := hb1' x hx
          have hne1 : x ≠ 1 := fun h => by
            subst h; have : 1 ∈ C := by rw [hC_L']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
            have := Multiset.count_pos.mpr this; clear * - this hC0; omega
          clear * - hx1 hne1; omega))
      rw [hLb2_eq] at hgtB; clear * - hgtB hbsum' hd_eq hq45; omega)
    (fun _ => by
      have hLc_s : Lc'.length ≤ Lc'.sum := by rcases list_sum_sub_len_filter_ge2 hsc' hc1' with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
      have hMC_ge : Lb'.length ≤ (Lc'.sum - Lc'.length) + 5 - 4 := by
        clear * - hcsum' hd_eq hcard' hq45 hLc_s; omega
      have hkb_le : gcMinK Lb' 3 p ≤ Lb'.length := (gcMinK_spec (by clear * - hbsum' hd_eq hq45; omega)).1
      refine ⟨by clear * - hkb_le hMC_ge; omega, fun heq => ?_⟩
      have hkb_eq : gcMinK Lb' 3 p = Lb'.length := by clear * - heq hkb_le hMC_ge; omega
      rw [hkb_eq, maxSum_length]; clear * - hbsum' hd_eq hq45 hsA1; omega)
    (fun hp5' => by clear * - hp5' hp6; omega) (by simp only [↓reduceIte]; clear * - hsA1; omega) (fun _ h7 => by clear * - h7; omega)
  have hres := h1_r2_gc_super_p_corner (d := d) (p := p) (q := q) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 3) (w₂ := 2) (v₂ := 1) (c_leaf := 1) (s₂ := 0)
    (rB := 0) (rC := 0) (d_hi := p + sA)
    (by clear * - hp6; omega) (by clear * - hq45; omega) (Nat.zero_le sA) hd_eq rfl rfl
    (by decide) (by decide) le_rfl (by decide) le_rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    hsb' hsc' hb1' hc1' (fun x hx => le_trans (hble2' x hx) (by decide)) (fun y hy => le_trans (hcle' y hy) (by decide))
    hgb' hgc' ⟨2, h2_Lb', by decide⟩ ⟨1, h1_Lc', by decide⟩ (Or.inr ⟨1, h1_Lc', by decide⟩)
    hcard' hbsum' hcsum' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Nat.le_add_right _ _) le_rfl (by clear * - hbsum' hd_eq hq45; omega) (by clear * - hcsum' hd_eq hq45; omega)
    (Or.inr ⟨rfl, by clear * - hbsum' hd_eq hq45; omega, hb'_ne⟩)
    (Or.inl (by clear * - hcsum' hd_eq hq45; omega))
    (Or.inr (Or.inl (by clear * - hcsum' hd_eq hq45; omega))) hlo_p
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, ← hC_L'], by rw [hfz, ← hB_L'], hxyz, htr⟩

/-- Helper: `corner53` main `GC_SUPER` branch (after `pb_q4_v5`, `pb_q5_v5`, `sw33`). -/
private lemma h1_2inA_sbc2_corner53_main {d p q sA W₂ : ℕ} {B C B_rem C_rem : Multiset ℕ}
    (hq45 : q = 4 ∨ q = 5) (hp6 : 6 ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hCr2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hB_eq : B = 5 ::ₘ W₂ ::ₘ B_rem) (hC_eq : C = 3 ::ₘ 3 ::ₘ C_rem)
    (hW23 : 3 ≤ W₂) (hW25_le : W₂ ≤ 5)
    (hB_le : ∀ x ∈ B_rem, x ≤ W₂) (hB_ge2 : 1 ≤ (B_rem.filter (2 ≤ ·)).card)
    (_hC_pos : ∀ y ∈ C_rem, 1 ≤ y) (hC_le2 : ∀ y ∈ C_rem, y ≤ 2) (h2_Crem : 2 ∈ C_rem)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (h3_1s : 3 ≤ 2 * sA + B.count 1 + C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1B : ¬ (∃ W : ℕ, ∀ x ∈ B, x = 1 ∨ x = W))
    (hB_sp2 : (∃ x ∈ B, 2 ≤ x ∧ x ≤ 3) ∨ 3 ≤ B.count 1 + C.count 1)
    (hB_le5 : ∀ x ∈ B, x ≤ 5)
    (hpbv5 : ¬ (q = 4 ∧ W₂ = 5 ∧ 1 ∈ B))
    (hpb5v5 : ¬ (q = 5 ∧ W₂ = 5 ∧ 2 ≤ B.count 1 ∧ 1 ∈ C_rem))
    (hsw33 : ¬ (C.count 1 = 0 ∧ W₂ = 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hdecomp : ∃ (c_leaf s₂ rB rC : ℕ) (Lb' Lc' : List ℕ),
      Lb'.Pairwise (· ≤ ·) ∧ Lc'.Pairwise (· ≤ ·) ∧
      ((c_leaf = 1 ∧ s₂ = 0 ∧ rB + rC = 1 ∧ 1 ∈ C_rem ∧ (rC = 1 → 1 ≤ sA)) ∨
       (c_leaf = 2 ∧ s₂ = 1 ∧ rB = 1 ∧ rC = 0 ∧ 1 ≤ sA ∧ 4 ≤ W₂ ∧ C.count 1 = 0)) ∧
      B = 5 ::ₘ W₂ ::ₘ ((Lb' : Multiset ℕ) + Multiset.replicate rB 1) ∧
      C = 3 ::ₘ 3 ::ₘ (c_leaf ::ₘ ((Lc' : Multiset ℕ) + Multiset.replicate rC 1)) := by
    by_cases h1C : 1 ∈ C_rem
    · set C_rem1 := C_rem.erase 1
      have hC_rem_eq : 1 ::ₘ C_rem1 = C_rem := Multiset.cons_erase h1C
      by_cases h1B : 1 ∈ B_rem
      · rcases exists_sorted_list (B_rem.erase 1) with ⟨Lb', hLb_eq, hsb⟩
        rcases exists_sorted_list C_rem1 with ⟨Lc', hLc_eq, hsc⟩
        exact ⟨1, 0, 1, 0, Lb', Lc', hsb, hsc, Or.inl ⟨rfl, rfl, rfl, h1C, fun h => by clear * - h; omega⟩,
          by rw [hB_eq, hLb_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.cons_erase h1B],
          by rw [hC_eq, ← hC_rem_eq, hLc_eq, Multiset.replicate_zero, add_zero]⟩
      · have hB0 : B.count 1 = 0 := by
          rw [hB_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by clear * - hW23; omega)]
          exact Multiset.count_eq_zero.mpr h1B
        have hsA1 : 1 ≤ sA := by by_contra h0; have := (hsA0 (by clear * - h0; omega)).1; clear * - this hB0; omega
        have h1C2 : 1 ∈ C_rem1 := by
          have : C.count 1 = C_rem1.count 1 + 1 := by
            rw [hC_eq, ← hC_rem_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide), Multiset.count_cons_self]
          exact Multiset.count_pos.mp (by clear * - this hsBC hB0; omega)
        rcases exists_sorted_list B_rem with ⟨Lb', hLb_eq, hsb⟩
        rcases exists_sorted_list (C_rem1.erase 1) with ⟨Lc', hLc_eq, hsc⟩
        exact ⟨1, 0, 0, 1, Lb', Lc', hsb, hsc, Or.inl ⟨rfl, rfl, rfl, h1C, fun _ => hsA1⟩,
          by rw [hB_eq, hLb_eq, Multiset.replicate_zero, add_zero],
          by rw [hC_eq, ← hC_rem_eq, hLc_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.cons_erase h1C2]⟩
    · have hC0 : C.count 1 = 0 := by
        rw [hC_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide)]
        exact Multiset.count_eq_zero.mpr h1C
      have hW24 : 4 ≤ W₂ := by by_contra hlt; exact hsw33 ⟨hC0, by clear * - hlt hW23; omega⟩
      have hsA1 : 1 ≤ sA := by by_contra h0; have := (hsA0 (by clear * - h0; omega)).2; clear * - this hC0; omega
      have h1B : 1 ∈ B_rem := by
        have : B.count 1 = B_rem.count 1 := by
          rw [hB_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by clear * - hW23; omega)]
        exact Multiset.count_pos.mp (by clear * - this hsBC hC0; omega)
      rcases exists_sorted_list (B_rem.erase 1) with ⟨Lb', hLb_eq, hsb⟩
      rcases exists_sorted_list (C_rem.erase 2) with ⟨Lc', hLc_eq, hsc⟩
      exact ⟨2, 1, 1, 0, Lb', Lc', hsb, hsc, Or.inr ⟨rfl, rfl, rfl, rfl, hsA1, hW24, hC0⟩,
        by rw [hB_eq, hLb_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.cons_erase h1B],
        by rw [hC_eq, hLc_eq, Multiset.replicate_zero, add_zero, Multiset.cons_erase h2_Crem]⟩
  rcases hdecomp with ⟨c_leaf, s₂, rB, rC, Lb', Lc', hsb, hsc, hpar, hB_L, hC_L⟩
  have hnot_q4_W5_rB1 : ¬ (q = 4 ∧ W₂ = 5 ∧ rB = 1) := by
    intro ⟨hq4', hW25, hrB1⟩
    have h1B : 1 ∈ B := by
      rw [hB_L, hrB1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))))
    exact hpbv5 ⟨hq4', hW25, h1B⟩
  have hb1 : ∀ x ∈ Lb', 1 ≤ x := fun x hx =>
    hB.1 x (by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
  have hc1 : ∀ y ∈ Lc', 1 ≤ y := fun y hy =>
    hC.1 y (by rw [hC_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have hble : ∀ x ∈ Lb', x ≤ 5 := fun x hx =>
    hB_le5 x (by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
  have hcle2 : ∀ y ∈ Lc', y ≤ 2 := fun y hy => by
    have hEq : C_rem = c_leaf ::ₘ ((Lc' : Multiset ℕ) + Multiset.replicate rC 1) :=
      multiset_cons_inj (multiset_cons_inj (hC_eq.symm.trans hC_L))
    exact hC_le2 y (by rw [hEq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))
  have hcle : ∀ y ∈ Lc', y ≤ 3 := fun y hy => le_trans (hcle2 y hy) (by decide)
  have hnot_c1Lb' : ¬ (∀ x ∈ Lb', x = 1 ∨ x = 5) := fun hall => hnot_c1B ⟨5, fun x hx => by
    by_cases hW25 : W₂ = 5
    · rw [hB_L, hW25] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact Or.inr rfl
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact Or.inr rfl
        · rcases Multiset.mem_add.mp hx with hx | hx
          · exact hall x (Multiset.mem_coe.mp hx)
          · exact Or.inl (Multiset.eq_of_mem_replicate hx)
    · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B_rem.filter (2 ≤ ·)).card by clear * - hB_ge2; omega)) with ⟨z, hz⟩
      have hz_m := (Multiset.mem_filter.mp hz).1
      have hz2 := (Multiset.mem_filter.mp hz).2
      have hz_lt : z < 5 := by have := hB_le z hz_m; clear * - this hW25 hW25_le; omega
      have hEq : B_rem = (Lb' : Multiset ℕ) + Multiset.replicate rB 1 :=
        multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
      rw [hEq] at hz_m
      rcases Multiset.mem_add.mp hz_m with h | h
      · rcases hall z (Multiset.mem_coe.mp h) with h1 | h5
        · clear * - h1 hz2; omega
        · clear * - h5 hz_lt; omega
      · have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega⟩
  have hgb : maxGapOk (5 - 2) Lb' := maxGapOk_of_not_const1 (by decide) hsb hb1 hble hnot_c1Lb'
  have hgc : maxGapOk (3 - 2) Lc' := maxGapOk_of_le_add hc1 hcle2 (by decide)
  have hnot_all_b : ∃ x ∈ Lb', x < 5 := by
    by_contra hno; push Not at hno
    exact hnot_c1Lb' (fun x hx => Or.inr (le_antisymm (hble x hx) (hno x hx)))
  have hLb_cs : B.card = Lb'.length + 2 + rB ∧ B.sum = Lb'.sum + 5 + W₂ + rB := by
    rw [hB_L]; simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate,
      Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact ⟨by clear * -; omega, by clear * -; omega⟩
  have hLc_cs : C.card = Lc'.length + 3 + rC ∧ C.sum = Lc'.sum + 6 + c_leaf + rC := by
    rw [hC_L]; simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate,
      Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact ⟨by clear * -; omega, by clear * -; omega⟩
  have hbsum : Lb'.sum + 5 + W₂ + rB = d := by rw [← hLb_cs.2, hB.2.1]
  have hcsum : Lc'.sum + 3 + 3 + c_leaf + rC = d := by have := hLc_cs.2; rw [hC.2.1] at this; clear * - this; omega
  have hcard : Lb'.length + Lc'.length + rB + rC = p + q - 6 := by
    clear * - hcard_tot hd_eq hLb_cs hLc_cs hq45 hp6; omega
  have hb_ge2 : 1 ≤ (Lb'.filter (2 ≤ ·)).length := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B_rem.filter (2 ≤ ·)).card by clear * - hB_ge2; omega)) with ⟨z, hz⟩
    have hz_m := (Multiset.mem_filter.mp hz).1
    have hz2 := (Multiset.mem_filter.mp hz).2
    have hEq : B_rem = (Lb' : Multiset ℕ) + Multiset.replicate rB 1 :=
      multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
    rw [hEq] at hz_m
    rcases Multiset.mem_add.mp hz_m with h | h
    · exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr ⟨Multiset.mem_coe.mp h, decide_eq_true hz2⟩⟩
    · exfalso; have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega
  have hLc'_ne : 1 ≤ (Lc'.filter (2 ≤ ·)).length := by
    rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _, hC0⟩
    · have hrf : (Multiset.replicate rC 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx => by have := Multiset.eq_of_mem_replicate hx; clear * - this; omega)
      have hf : (C.filter (2 ≤ ·)).card = 2 + (Lc'.filter (2 ≤ ·)).length := by
        rw [hC_L, Multiset.filter_cons_of_pos _ (by decide), Multiset.filter_cons_of_pos _ (by decide),
          Multiset.filter_cons_of_neg _ (by decide), Multiset.filter_add, hrf, add_zero,
          Multiset.card_cons, Multiset.card_cons, Multiset.filter_coe, Multiset.coe_card]
        clear * -; omega
      clear * - hf hCr2; omega
    · rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hl, hs, _⟩
      have hno3 := list_sum_le_two_len_of_no3 hsc hc1 hcle2
      have hoC0 : oC = 0 := by
        have hco := sorted_list_count_one hsc hc1
        rw [hC_L, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide),
          Multiset.count_cons_of_ne (by decide), Multiset.replicate_zero, add_zero, hco] at hC0
        clear * - hC0 hl; omega
      clear * - hl hs hno3 hoC0 hcsum hd_eq hp6 hq45 hsA1; omega
  have hnot_all_c : ∃ y ∈ Lc', y < 3 := by
    rcases List.length_pos_iff_exists_mem.mp (by clear * - hLc'_ne; omega : 0 < (Lc'.filter (2 ≤ ·)).length) with ⟨z, hz⟩
    exact ⟨z, (List.mem_filter.mp hz).1, by have := hcle2 z (List.mem_filter.mp hz).1; clear * - this; omega⟩
  have hB1_eq : B.count 1 = (Lb'.length - (Lb'.filter (2 ≤ ·)).length) + rB := by
    rw [hB_L, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by clear * - hW23; omega),
      Multiset.count_add, Multiset.count_replicate_self, sorted_list_count_one hsb hb1]
  have hC1_eq : C.count 1 = (Lc'.length - (Lc'.filter (2 ≤ ·)).length) + (if c_leaf = 1 then 1 else 0) + rC := by
    rw [hC_L, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide),
      Multiset.count_cons, Multiset.count_add, Multiset.count_replicate_self, sorted_list_count_one hsc hc1]
    by_cases hc1' : c_leaf = 1
    · subst hc1'; simp only [↓reduceIte]; clear * -; omega
    · simp only [hc1', Ne.symm hc1', ↓reduceIte]; clear * -; omega
  have hsp2 : (∃ x ∈ Lb', x + 2 ≤ 5) ∨ (∃ y ∈ Lc', y + 2 ≤ 3) := by
    by_cases hx3 : ∃ x ∈ Lb', x ≤ 3
    · rcases hx3 with ⟨x, hx, hx3⟩; exact Or.inl ⟨x, hx, by clear * - hx3; omega⟩
    · by_cases h1c : 1 ∈ Lc'
      · exact Or.inr ⟨1, h1c, by decide⟩
      · exfalso
        rcases hB_sp2 with ⟨x, hxB, hx2, hx3'⟩ | hs3
        · by_cases hW2_eq : x = W₂ ∧ x ∉ Lb'
          · rcases List.length_pos_iff_exists_mem.mp (by
              have := list_sum_sub_len_filter_ge2 hsb hb1; rcases this with ⟨_, hl, _⟩; clear * - hl hb_ge2; omega : 0 < Lb'.length) with ⟨z, hz⟩
            have hEq : B_rem = (Lb' : Multiset ℕ) + Multiset.replicate rB 1 :=
              multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
            have hzB : z ∈ B_rem := by rw [hEq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hz))
            exact hx3 ⟨z, hz, by have := hB_le z hzB; clear * - this hW2_eq hx3'; omega⟩
          · rw [hB_L] at hxB
            rcases Multiset.mem_cons.mp hxB with rfl | hxB
            · clear * - hx3'; omega
            · rcases Multiset.mem_cons.mp hxB with rfl | hxB
              · by_cases hmem : x ∈ Lb'
                · exact hx3 ⟨x, hmem, hx3'⟩
                · exact hW2_eq ⟨rfl, hmem⟩
              · rcases Multiset.mem_add.mp hxB with hxB | hxB
                · exact hx3 ⟨x, Multiset.mem_coe.mp hxB, hx3'⟩
                · have := Multiset.eq_of_mem_replicate hxB; clear * - this hx2; omega
        · have h1b_zero : (Lb' : Multiset ℕ).count 1 = 0 :=
            Multiset.count_eq_zero.mpr (fun h => hx3 ⟨1, Multiset.mem_coe.mp h, by decide⟩)
          have h1c_zero : (Lc' : Multiset ℕ).count 1 = 0 :=
            Multiset.count_eq_zero.mpr (fun h => h1c (Multiset.mem_coe.mp h))
          rw [sorted_list_count_one hsb hb1] at h1b_zero
          rw [sorted_list_count_one hsc hc1] at h1c_zero
          rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _, hC0⟩
          · simp only [↓reduceIte] at hC1_eq
            clear * - hs3 hB1_eq hC1_eq h1b_zero h1c_zero hrt; omega
          · clear * - hs3 hB1_eq h1b_zero hC0; omega
  set d_hi := p + (sA - s₂)
  have hs₂_le : s₂ ≤ sA := by
    rcases hpar with ⟨_, rfl, _⟩ | ⟨_, rfl, _, _, hsA1, _⟩
    · exact Nat.zero_le sA
    · exact hsA1
  have hd_hi_b : d_hi ≤ Lb'.sum + 4 := by
    rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, hW24, _⟩
    · clear * - hbsum hd_eq hq45 hW25_le hrt hnot_q4_W5_rB1; omega
    · clear * - hbsum hd_eq hq45 hW25_le hsA1 hW24; omega
  have hd_hi_c : d_hi ≤ Lc'.sum + 2 := by
    rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _⟩
    · clear * - hcsum hd_eq hq45 hrt; omega
    · clear * - hcsum hd_eq hq45 hsA1; omega
  have hhi_tbp : Lb'.sum + 5 - d_hi ≤ 4 := by
    rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, hW24, _⟩
    · clear * - hbsum hd_eq hq45 hW23 hrt; omega
    · clear * - hbsum hd_eq hq45 hsA1 hW24; omega
  have hhi_tcp : Lc'.sum + 3 - d_hi ≤ 2 ∨ (5 ≤ q ∧ Lc'.sum + 3 - d_hi ≤ 4 ∧ 1 ≤ (Lc'.filter (2 ≤ ·)).length) := by
    rcases hq45 with rfl | rfl
    · left
      rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _⟩
      · clear * - hcsum hd_eq hrt; omega
      · clear * - hcsum hd_eq hsA1; omega
    · right; refine ⟨le_rfl, ?_, hLc'_ne⟩
      rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _⟩
      · clear * - hcsum hd_eq hrt; omega
      · clear * - hcsum hd_eq hsA1; omega
  have hhi_both : (Lb'.sum + 5 - d_hi ≤ 5 - 2) ∨ (Lc'.sum + 3 - d_hi ≤ 3 - 2) ∨
      (Lb'.sum + 5 - d_hi ≤ 5 - 1 ∧ Lc'.sum + 3 - d_hi ≤ 3 - 1 ∧ p - 2 ≤ Lb'.length + Lc'.length) := by
    rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, hW24, _⟩
    · by_cases h530 : q = 5 ∧ W₂ = 3 ∧ rB = 0
      · right; right
        refine ⟨by clear * - hbsum hd_eq h530; omega,
          by clear * - hcsum hd_eq h530 hrt; omega,
          by clear * - hcard h530 hrt hp6; omega⟩
      · left; clear * - hbsum hd_eq hq45 hW23 hrt h530; omega
    · left; clear * - hbsum hd_eq hq45 hsA1 hW24; omega
  have hLb'_s : Lb'.length ≤ Lb'.sum := by rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hLc'_s : Lc'.length ≤ Lc'.sum := by rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hlo_p := h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := q) (sA := sA)
    (W₁ := 5) (W₂ := W₂) (V₁ := 3) (V₂ := 3) (c_leaf := c_leaf) (rB := rB) (rC := rC) (d_hi := d_hi)
    (by clear * - hp6; omega) (by clear * - hq45; omega) (by clear * - hq45; omega) hd_eq
    (by decide) (by decide) (by decide) hW23 hW25_le (by decide) le_rfl
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hpar with ⟨_, _, hrt, _⟩ | ⟨_, _, rfl, rfl, _⟩
        · clear * - hrt; omega
        · decide)
    (fun h => by clear * - h; omega) (fun h => by clear * - h; omega)
    hsb hsc hb1 hc1 hble hcle hb_ge2 hLc'_ne hcard hbsum hcsum
    (le_trans (Nat.le_add_right _ _) hd_hi_b) (le_trans (Nat.le_add_right _ _) hd_hi_c)
    (fun hgtB => by
      have hnot_W5r1 : ¬ (W₂ = 5 ∧ rB = 1 ∧ sA = 0) := by
        intro ⟨hW25, hrB1, hsA0'⟩
        rcases hpar with ⟨rfl, rfl, hrt, h1C, _⟩ | ⟨_, _, _, _, hsA1, _⟩
        · rcases hq45 with rfl | rfl
          · exact hnot_q4_W5_rB1 ⟨rfl, hW25, hrB1⟩
          · rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hlB, hsB, _⟩
            have hoB1 : 1 ≤ oB := by clear * - hgtB hsB hbsum hd_eq hW25 hrB1 hsA0'; omega
            have hB1_2 : 2 ≤ B.count 1 := by clear * - hB1_eq hlB hoB1 hrB1; omega
            exact hpb5v5 ⟨rfl, hW25, hB1_2, h1C⟩
        · clear * - hsA1 hsA0'; omega
      have hMB_ge : Lc'.length ≤ (Lb'.sum - Lb'.length) + 5 - 4 := by
        rcases hpar with ⟨rfl, rfl, hrt, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _, _⟩
        · clear * - hbsum hd_eq hcard hW25_le hrt hq45 hnot_W5r1 hLb'_s; omega
        · clear * - hbsum hd_eq hcard hW25_le hsA1 hq45 hLb'_s; omega
      have hkc_le : gcMinK Lc' 3 p ≤ Lc'.length := (gcMinK_spec (le_trans (Nat.le_add_right _ _) hd_hi_c)).1
      refine ⟨by clear * - hkc_le hMB_ge; omega, fun heq => ?_⟩
      have hkc_eq : gcMinK Lc' 3 p = Lc'.length := by clear * - heq hkc_le hMB_ge; omega
      rw [hkc_eq, maxSum_length]
      rcases hpar with ⟨rfl, rfl, hrt, _, hrC_sA⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _, _⟩
      · by_cases hrC1 : rC = 1
        · have hsA1 := hrC_sA hrC1
          clear * - hcsum hd_eq hq45 hrC1 hsA1; omega
        · clear * - hcsum hd_eq hq45 hrt hrC1; omega
      · clear * - hcsum hd_eq hq45 hsA1; omega)
    (fun _ => by
      have hMC_gt : Lb'.length + 1 ≤ (Lc'.sum - Lc'.length) + 3 - 4 := by
        rcases hpar with ⟨rfl, rfl, hrt, _, hrC_sA⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _, _⟩
        · by_cases hrC1 : rC = 1
          · have hsA1 := hrC_sA hrC1
            clear * - hcsum hd_eq hcard hq45 hrt hrC1 hsA1 hLc'_s; omega
          · clear * - hcsum hd_eq hcard hq45 hrt hrC1 hLc'_s; omega
        · clear * - hcsum hd_eq hcard hq45 hsA1 hLc'_s; omega
      have hkb_le : gcMinK Lb' 5 p ≤ Lb'.length := (gcMinK_spec (le_trans (Nat.le_add_right _ _) hd_hi_b)).1
      refine ⟨by clear * - hkb_le hMC_gt; omega, fun heq => by clear * - heq hkb_le hMC_gt; omega⟩)
    (fun hp5' => by clear * - hp5' hp6; omega)
    (by rcases hpar with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, rfl, rfl, hsA1, _⟩
        · simp only [↓reduceIte] at hC1_eq ⊢; clear * - h3_1s hB1_eq hC1_eq; omega
        · simp only [show ¬ ((2 : ℕ) = 1) by decide, ↓reduceIte]; clear * - hsA1; omega)
    (fun _ h7 => by clear * - h7; omega)
  have hres := h1_r2_gc_super_p_corner (d := d) (p := p) (q := q) (sA := sA)
    (W₁ := 5) (W₂ := W₂) (V₁ := 3) (V₂ := 3) (w₂ := c_leaf + 1) (v₂ := 1) (c_leaf := c_leaf) (s₂ := s₂)
    (rB := rB) (rC := rC) (d_hi := d_hi)
    (by clear * - hp6; omega) (by clear * - hq45; omega) hs₂_le hd_eq (by clear * -; omega)
    (by rcases hpar with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl)
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _, _, _, _, hW24, _⟩
        · clear * - hW23; omega
        · clear * - hW24; omega)
    le_rfl (by decide) (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hpar with ⟨rfl, _⟩ | ⟨rfl, _, _, _, _, hW24, _⟩
        · clear * - hW23; omega
        · clear * - hW24; omega)
    (by decide) (by decide) (by decide)
    (by rcases hpar with ⟨_, _, hrt, _⟩ | ⟨_, _, rfl, rfl, _⟩
        · clear * - hrt; omega
        · decide)
    hsb hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2 hcard hbsum hcsum
    (Or.inl (by rcases hpar with ⟨_, _, hrt, _⟩ | ⟨_, _, rfl, rfl, _⟩
                · clear * - hrt; omega
                · decide))
    (Nat.le_add_right _ _) le_rfl hd_hi_b hd_hi_c (Or.inl hhi_tbp) hhi_tcp hhi_both hlo_p
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, ← hB_L], by rw [hfz, ← hC_L], hxyz, htr⟩

/-- Helper: `h1_2inA_generic_sbc2` corner `(q = 4 ∨ q = 5) ∧ W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2`. -/
private lemma h1_2inA_sbc2_corner53 {d p q sA : ℕ} {B C : Multiset ℕ}
    (hq45 : q = 4 ∨ q = 5) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBr2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hCr2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hCr3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (h3_1s : 3 ≤ 2 * sA + B.count 1 + C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1B : ¬ (∃ W : ℕ, ∀ x ∈ B, x = 1 ∨ x = W))
    (hB_sp2 : (∃ x ∈ B, 2 ≤ x ∧ x ≤ 3) ∨ 3 ≤ B.count 1 + C.count 1)
    (hB_max5 : 5 ∈ B ∧ ∀ x ∈ B, x ≤ 5)
    (hC_332 : ∃ C_rem : Multiset ℕ, C = 3 ::ₘ 3 ::ₘ C_rem ∧ ∀ y ∈ C_rem, y ≤ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hqp; have _ := hp5; have _ := hCr3
  rcases extract_top2_ge3_rem hB hBr2 hBr3 with ⟨W₁, W₂, B_rem, hB_eq, hW23, hW21, hB_le, _, hB_ge2⟩
  have hW15 : W₁ = 5 := le_antisymm (hB_max5.2 W₁ (by rw [hB_eq]; exact Multiset.mem_cons_self _ _))
    (by rcases Multiset.mem_cons.mp (by rw [← hB_eq]; exact hB_max5.1) with h | h
        · clear * - h; omega
        · rcases Multiset.mem_cons.mp h with h | h
          · clear * - h hW21; omega
          · have := hB_le 5 h; clear * - this hW21; omega)
  subst hW15
  rcases hC_332 with ⟨C_rem, hC_eq, hC_le2⟩
  have hC_pos : ∀ y ∈ C_rem, 1 ≤ y := fun y hy =>
    hC.1 y (by rw [hC_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
  have hC_sum_eq : 2 * C.card = d - 2 + C.count 1 := by
    rcases exists_sorted_list C_rem with ⟨Lc0, hLc0_eq, hsc0⟩
    have hno3 : ∀ y ∈ Lc0, y ≤ 2 := fun y hy => hC_le2 y (by rw [← hLc0_eq]; exact Multiset.mem_coe.mpr hy)
    have hpos0 : ∀ y ∈ Lc0, 1 ≤ y := fun y hy => hC_pos y (by rw [← hLc0_eq]; exact Multiset.mem_coe.mpr hy)
    have h2 := list_sum_le_two_len_of_no3 hsc0 hpos0 hno3
    have hc1 : C.count 1 = Lc0.length - (Lc0.filter (2 ≤ ·)).length := by
      rw [hC_eq, ← hLc0_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide)]
      exact sorted_list_count_one hsc0 hpos0
    have hcC : C.card = Lc0.length + 2 := by rw [hC_eq, ← hLc0_eq]; simp only [Multiset.card_cons, Multiset.coe_card]
    have hsC : C.sum = Lc0.sum + 6 := by rw [hC_eq, ← hLc0_eq]; simp only [Multiset.sum_cons, Multiset.sum_coe]; clear * -; omega
    rw [hC.2.1] at hsC
    clear * - h2 hc1 hcC hsC; omega
  have hp6 : 6 ≤ p := by
    by_contra hlt; have hp5' : p = 5 := by clear * - hlt hp5; omega
    have hBc3 : 3 ≤ B.card := by have := Multiset.card_le_card (Multiset.filter_le (2 ≤ ·) B); clear * - this hBr2; omega
    have hB_s1 : B.count 1 ≤ B.card - 3 := by
      rcases exists_sorted_list B with ⟨LB, hLB_eq, hsLB⟩
      have hposB : ∀ x ∈ LB, 1 ≤ x := fun x hx => hB.1 x (by rw [← hLB_eq]; exact Multiset.mem_coe.mpr hx)
      have hc1 : B.count 1 = LB.length - (LB.filter (2 ≤ ·)).length := by
        rw [← hLB_eq]; exact sorted_list_count_one hsLB hposB
      have hlenB : B.card = LB.length := by rw [← hLB_eq]; simp
      have hfilt : (B.filter (2 ≤ ·)).card = (LB.filter (2 ≤ ·)).length := by
        rw [← hLB_eq]; simp [Multiset.filter_coe]
      clear * - hc1 hlenB hfilt hBr2; omega
    clear * - hC_sum_eq hcard_tot hd_eq hq45 hp5' hBc3 hB_s1 hsBC h3_1s; omega
  have h2_Crem : 2 ∈ C_rem := by
    have hf : (C_rem.filter (2 ≤ ·)).card + 2 = (C.filter (2 ≤ ·)).card := by
      rw [hC_eq]; simp
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (C_rem.filter (2 ≤ ·)).card by clear * - hf hCr2; omega)) with ⟨z, hz⟩
    have hz_m := (Multiset.mem_filter.mp hz).1
    have hz2 := (Multiset.mem_filter.mp hz).2
    have hzl := hC_le2 z hz_m
    have : z = 2 := by clear * - hz2 hzl; omega
    subst this; exact hz_m
  by_cases hpbv5 : q = 4 ∧ W₂ = 5 ∧ 1 ∈ B
  · rcases hpbv5 with ⟨rfl, hW25, h1B⟩
    have h1_Brem : 1 ∈ B_rem := by
      rw [hB_eq, hW25] at h1B
      rcases Multiset.mem_cons.mp h1B with h | h
      · clear * - h; omega
      · rcases Multiset.mem_cons.mp h with h | h
        · clear * - h; omega
        · exact h
    set B_rem1 := B_rem.erase 1
    have hB_rem_eq : 1 ::ₘ B_rem1 = B_rem := Multiset.cons_erase h1_Brem
    have hok_1 : 1 ∈ C_rem ∨ 1 ∈ B_rem1 := by
      have hcB : B.count 1 = B_rem1.count 1 + 1 := by
        rw [hB_eq, hW25, ← hB_rem_eq, Multiset.count_cons_of_ne (by decide),
          Multiset.count_cons_of_ne (by decide), Multiset.count_cons_self]
      have hcC : C.count 1 = C_rem.count 1 := by
        rw [hC_eq, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide)]
      by_cases h1c : 1 ≤ C_rem.count 1
      · exact Or.inl (Multiset.count_pos.mp (by clear * - h1c; omega))
      · exact Or.inr (Multiset.count_pos.mp (by clear * - h1c hcB hcC hsBC; omega))
    have hres := h1_r2_pb_q4_v5 (d := d) (p := p) (sA := sA) (V₁ := 5) (V₂ := 5) (B' := C_rem) (C' := B_rem1)
      (by clear * - hp6; omega) hd_eq (by decide) le_rfl hC_pos
      (fun y hy => hB.1 y (by rw [hB_eq, ← hB_rem_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
      ⟨2, h2_Crem, le_rfl⟩
      (by have hcC : C.card = C_rem.card + 2 := by rw [hC_eq]; simp only [Multiset.card_cons]
          have hcB : B.card = B_rem1.card + 3 := by rw [hB_eq, ← hB_rem_eq]; simp only [Multiset.card_cons]
          clear * - hcard_tot hcB hcC hd_eq; omega)
      (by have hsC : C.sum = 3 + 3 + C_rem.sum := by rw [hC_eq]; simp only [Multiset.sum_cons]; clear * -; omega
          rw [← hsC, hC.2.1])
      (by have hsB : B.sum = 5 + 5 + 1 + B_rem1.sum := by rw [hB_eq, hW25, ← hB_rem_eq]; simp only [Multiset.sum_cons]; clear * -; omega
          rw [← hsB, hB.2.1])
      (Or.inr hok_1)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, ← hC_eq], by rw [hfz, hB_eq, hW25, ← hB_rem_eq], hxyz, htr⟩
  · by_cases hpb5v5 : q = 5 ∧ W₂ = 5 ∧ 2 ≤ B.count 1 ∧ 1 ∈ C_rem
    · rcases hpb5v5 with ⟨rfl, hW25, hB1_2, h1C⟩
      have h1_Brem : 1 ∈ B_rem := by
        have : B.count 1 = B_rem.count 1 := by
          rw [hB_eq, hW25, Multiset.count_cons_of_ne (by decide), Multiset.count_cons_of_ne (by decide)]
        exact Multiset.count_pos.mp (by clear * - this hB1_2; omega)
      set B_rem1 := B_rem.erase 1
      set C_rem1 := C_rem.erase 1
      have hB_rem_eq : 1 ::ₘ B_rem1 = B_rem := Multiset.cons_erase h1_Brem
      have hC_rem_eq : 1 ::ₘ C_rem1 = C_rem := Multiset.cons_erase h1C
      have h2_Crem1 : 2 ∈ C_rem1 := (Multiset.mem_erase_of_ne (by decide)).mpr h2_Crem
      have hres := h1_r2_pb_q5_v5 (d := d) (p := p) (sA := sA) (B' := C_rem1) (C' := B_rem1)
        (by clear * - hp6; omega) hd_eq
        (fun x hx => hC_pos x (by rw [← hC_rem_eq]; exact Multiset.mem_cons_of_mem hx))
        (fun y hy => hB.1 y (by rw [hB_eq, ← hB_rem_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
        ⟨2, h2_Crem1, le_rfl⟩
        (by have hcC : C.card = C_rem1.card + 3 := by rw [hC_eq, ← hC_rem_eq]; simp only [Multiset.card_cons]
            have hcB : B.card = B_rem1.card + 3 := by rw [hB_eq, ← hB_rem_eq]; simp only [Multiset.card_cons]
            clear * - hcard_tot hcB hcC hd_eq; omega)
        (by have hsC : C.sum = 3 + 3 + 1 + C_rem1.sum := by rw [hC_eq, ← hC_rem_eq]; simp only [Multiset.sum_cons]; clear * -; omega
            rw [← hsC, hC.2.1])
        (by have hsB : B.sum = 5 + 5 + 1 + B_rem1.sum := by rw [hB_eq, hW25, ← hB_rem_eq]; simp only [Multiset.sum_cons]; clear * -; omega
            rw [← hsB, hB.2.1])
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, hC_eq, ← hC_rem_eq],
        by rw [hfz, hB_eq, hW25, ← hB_rem_eq], hxyz, htr⟩
    · by_cases hsw33 : C.count 1 = 0 ∧ W₂ = 3
      · rcases hsw33 with ⟨hC0, rfl⟩
        exact h1_2inA_sbc2_corner53_sw33 hq45 hp6 hd_eq hB hC hB_eq hC_eq hB_le hB_ge2 hC_pos hC_le2
          h2_Crem hsBC hsA0 hcard_tot hC0
      · exact h1_2inA_sbc2_corner53_main hq45 hp6 hd_eq hB hC hCr2 hB_eq hC_eq hW23 hW21 hB_le hB_ge2
          hC_pos hC_le2 h2_Crem hsBC hsA0 h3_1s hcard_tot hnot_c1B hB_sp2 hB_max5.2 hpbv5 hpb5v5 hsw33

/-- Helper: `corner_q4` subcase `V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 3 ∧ rC = 1`. -/
private lemma h1_2inA_sbc2_corner_q4_332
    {d p sA W₂ rB : ℕ} {B C B_rem C_rem : Multiset ℕ} {Lb : List ℕ}
    (hd_eq : p + 4 + 2 + sA = d) (hB : Branch d B) (hC : Branch d C)
    (hB_eq : B = 3 ::ₘ W₂ ::ₘ B_rem) (hC_eq : C = 4 ::ₘ 4 ::ₘ C_rem)
    (h1_Crem : 1 ∈ C_rem) (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ 3)
    (hB_le_all : ∀ x ∈ B, x ≤ 3) (hC_le_all : ∀ y ∈ C, y ≤ 4)
    (hC_ge2_rem : 1 ≤ (C_rem.filter (2 ≤ ·)).card)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1C : ¬ (∃ V : ℕ, ∀ y ∈ C, y = 1 ∨ y = V))
    (hB_L : B = 3 ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hnot_all_b : ∃ x ∈ Lb, x < 3)
    (hB0 : B.count 1 = 0) (hsA1 : 1 ≤ sA)
    (hpb1 : ¬ (2 ≤ B.count 3 ∧ 3 ≤ (B.filter (3 ≤ ·)).card)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hW23' : W₂ = 3 := by clear * - hW23 hW21; omega
  subst hW23'
  have h2_Lb : 2 ∈ Lb := by
    rcases hnot_all_b with ⟨x, hx, hlt⟩
    have hx1 := hb1 x hx
    have hne1 : x ≠ 1 := fun h1 => by
      subst h1; have : 1 ∈ B := by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
      have := Multiset.count_pos.mpr this; clear * - this hB0; omega
    have : x = 2 := by clear * - hx1 hlt hne1; omega
    subst this; exact hx
  have h2_Brem : 2 ∈ B_rem := by
    have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
      multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
    rw [hEq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h2_Lb))
  rcases exists_sorted_list C_rem with ⟨Lb', hLb'_eq, hsb'⟩
  rcases exists_sorted_list (B_rem.erase 2) with ⟨Lc', hLc'_eq, hsc'⟩
  have hC_L' : C = 4 ::ₘ 4 ::ₘ ((Lb' : Multiset ℕ) + Multiset.replicate 0 1) := by
    rw [hC_eq, hLb'_eq, Multiset.replicate_zero, add_zero]
  have hB_L' : B = 3 ::ₘ 3 ::ₘ (2 ::ₘ ((Lc' : Multiset ℕ) + Multiset.replicate 0 1)) := by
    rw [hB_eq, hLc'_eq, Multiset.replicate_zero, add_zero, Multiset.cons_erase h2_Brem]
  have hb1' : ∀ x ∈ Lb', 1 ≤ x := fun x hx =>
    hC.1 x (by rw [hC_eq, ← hLb'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
  have hc1' : ∀ y ∈ Lc', 1 ≤ y := fun y hy =>
    hB.1 y (by rw [hB_L']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have hble' : ∀ x ∈ Lb', x ≤ 4 := fun x hx =>
    hC_le_all x (by rw [hC_eq, ← hLb'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
  have hcle' : ∀ y ∈ Lc', y ≤ 3 := fun y hy =>
    hB_le_all y (by rw [hB_L']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have h1_Lb' : 1 ∈ Lb' := Multiset.mem_coe.mp (by rw [hLb'_eq]; exact h1_Crem)
  have hnot_c1Lb' : ¬ (∀ x ∈ Lb', x = 1 ∨ x = 4) := fun hall => hnot_c1C ⟨4, fun y hy => by
    rw [hC_eq, ← hLb'_eq] at hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact Or.inr rfl
    · rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact Or.inr rfl
      · exact hall y (Multiset.mem_coe.mp hy)⟩
  have hgb' : maxGapOk (4 - 2) Lb' := maxGapOk_of_not_const1 (by decide) hsb' hb1' hble' hnot_c1Lb'
  have hLc'_eq2 : ∀ y ∈ Lc', y = 2 := fun y hy => by
    have hy1 := hc1' y hy; have hyl := hcle' y hy
    have hne1 : y ≠ 1 := fun h => by
      subst h; have : 1 ∈ B := by rw [hB_L']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy)))))
      have := Multiset.count_pos.mpr this; clear * - this hB0; omega
    have hne3 : y ≠ 3 := fun h => by
      subst h
      have h3c : 3 ≤ B.count 3 := by
        rw [hB_L']; simp; exact hy
      have hf3 : 3 ≤ (B.filter (3 ≤ ·)).card := by
        have hsub : Multiset.replicate 3 3 ≤ B.filter (3 ≤ ·) :=
          Multiset.le_iff_count.mpr (fun a => by
            by_cases ha : a = 3
            · subst ha; rw [Multiset.count_replicate_self, Multiset.count_filter_of_pos (by decide)]; exact h3c
            · rw [Multiset.count_replicate, if_neg (Ne.symm ha)]; exact Nat.zero_le _)
        simpa using Multiset.card_le_card hsub
      exact hpb1 ⟨by clear * - h3c; omega, hf3⟩
    clear * - hy1 hyl hne1 hne3; omega
  have hgc' : maxGapOk (3 - 2) Lc' :=
    maxGapOk_of_le_add (lo := 2) (hi := 2) (fun y hy => by rw [hLc'_eq2 y hy]) (fun y hy => by rw [hLc'_eq2 y hy]) (by decide)
  have hcs_b' : C.card = Lb'.length + 2 ∧ C.sum = Lb'.sum + 8 := by
    rw [hC_L']; simp only [Multiset.replicate_zero, add_zero, Multiset.card_cons, Multiset.coe_card,
      Multiset.sum_cons, Multiset.sum_coe]; exact ⟨trivial, by clear * -; omega⟩
  have hcs_c' : B.card = Lc'.length + 3 ∧ B.sum = Lc'.sum + 8 := by
    rw [hB_L']; simp only [Multiset.replicate_zero, add_zero, Multiset.card_cons, Multiset.coe_card,
      Multiset.sum_cons, Multiset.sum_coe]; exact ⟨trivial, by clear * -; omega⟩
  have hLc'_sum : Lc'.sum = 2 * Lc'.length := by
    have h1 := list_sum_le_two_len_of_no3 hsc' hc1' (fun y hy => by rw [hLc'_eq2 y hy])
    have hfeq : Lc'.filter (fun y => decide (2 ≤ y)) = Lc' := List.filter_eq_self.mpr (fun y hy => by rw [hLc'_eq2 y hy]; decide)
    rw [hfeq] at h1; clear * - h1; omega
  have hC_ub4 : C.sum + 3 * C.count 1 ≤ 4 * C.card := by
    have h1 := list_sum_le_mul_sub_ones (U := 4) (by decide) hsb' hb1' hble'
    have hc1 : C.count 1 = Lb'.length - (Lb'.filter (2 ≤ ·)).length := by
      rw [hC_L', Multiset.replicate_zero, add_zero, Multiset.count_cons_of_ne (by decide),
        Multiset.count_cons_of_ne (by decide), sorted_list_count_one hsb' hb1']
    clear * - h1 hc1 hcs_b'; omega
  have hp6_c : 6 ≤ p := by
    have hBs := hB.2.1; have hCs := hC.2.1
    clear * - hC_ub4 hLc'_sum hcs_b' hcs_c' hcard_tot hd_eq hsA1 hsBC hB0 hBs hCs; omega
  have hLc'_ne : 1 ≤ (Lc'.filter (2 ≤ ·)).length := by
    have hfeq : Lc'.filter (fun y => decide (2 ≤ y)) = Lc' := List.filter_eq_self.mpr (fun y hy => by rw [hLc'_eq2 y hy]; decide)
    rw [hfeq]; have := hB.2.1; clear * - hLc'_sum hcs_c' hd_eq hp6_c hsA1 this; omega
  have hLb'_ne : 1 ≤ (Lb'.filter (2 ≤ ·)).length := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (C_rem.filter (2 ≤ ·)).card by clear * - hC_ge2_rem; omega)) with ⟨z, hz⟩
    exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr
      ⟨Multiset.mem_coe.mp (by rw [hLb'_eq]; exact (Multiset.mem_filter.mp hz).1), decide_eq_true (Multiset.mem_filter.mp hz).2⟩⟩
  have hnot_all_c' : ∃ y ∈ Lc', y < 3 := by
    rcases List.length_pos_iff_exists_mem.mp (by clear * - hLc'_ne; omega : 0 < (Lc'.filter (2 ≤ ·)).length) with ⟨z, hz⟩
    exact ⟨z, (List.mem_filter.mp hz).1, by rw [hLc'_eq2 z (List.mem_filter.mp hz).1]; decide⟩
  have hcard' : Lb'.length + Lc'.length + 0 + 0 = p + 4 - 6 := by clear * - hcs_b' hcs_c' hcard_tot hd_eq; omega
  have hbsum' : Lb'.sum + 4 + 4 + 0 = d := by have := hcs_b'.2; rw [hC.2.1] at this; clear * - this; omega
  have hcsum' : Lc'.sum + 3 + 3 + 2 + 0 = d := by have := hcs_c'.2; rw [hB.2.1] at this; clear * - this; omega
  have hLb'_s : Lb'.length ≤ Lb'.sum := by rcases list_sum_sub_len_filter_ge2 hsb' hb1' with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hlo_p := h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := 4) (W₂ := 4) (V₁ := 3) (V₂ := 3) (c_leaf := 2) (rB := 0) (rC := 0) (d_hi := p + (sA - 1))
    (by clear * - hp6_c; omega) le_rfl (by decide) hd_eq (by decide) (by decide) (by decide)
    (by decide) le_rfl (by decide) le_rfl (by decide) le_rfl (by decide)
    (fun _ h _ => by clear * - h; omega) (fun _ _ => rfl)
    hsb' hsc' hb1' hc1' hble' hcle' hLb'_ne hLc'_ne hcard' hbsum' hcsum'
    (by clear * - hbsum' hd_eq hsA1; omega) (by clear * - hcsum' hd_eq hsA1; omega)
    (fun _ => by
      have hMB_ge : Lc'.length ≤ (Lb'.sum - Lb'.length) + 4 - 4 := by clear * - hbsum' hd_eq hcard' hsA1 hLb'_s; omega
      have hkc_le : gcMinK Lc' 3 p ≤ Lc'.length := (gcMinK_spec (by clear * - hcsum' hd_eq hsA1; omega)).1
      refine ⟨by clear * - hkc_le hMB_ge; omega, fun heq => ?_⟩
      rw [show gcMinK Lc' 3 p = Lc'.length by clear * - heq hkc_le hMB_ge; omega, maxSum_length]
      clear * - hcsum' hd_eq hsA1; omega)
    (fun hgtC => by
      exfalso
      have hfeq : Lc'.filter (fun y => decide (2 ≤ y)) = Lc' := List.filter_eq_self.mpr (fun y hy => by rw [hLc'_eq2 y hy]; decide)
      rw [hfeq] at hgtC; clear * - hgtC hcsum' hd_eq hsA1; omega)
    (fun hp5' => by clear * - hp5' hp6_c; omega)
    (by simp only [show ¬ ((2 : ℕ) = 1) by decide, ↓reduceIte]
        have hc1 : C.count 1 = Lb'.length - (Lb'.filter (2 ≤ ·)).length := by
          rw [hC_L', Multiset.replicate_zero, add_zero, Multiset.count_cons_of_ne (by decide),
            Multiset.count_cons_of_ne (by decide), sorted_list_count_one hsb' hb1']
        clear * - hsA1 hsBC hB0 hc1; omega)
    (fun hp6' _ => by
      right; left; refine ⟨?_, rfl⟩
      by_contra hno4; push Not at hno4
      have h3u := list_sum_le_mul_sub_ones (U := 3) (by decide) hsb' hb1' (fun x hx => by have h1 := hble' x hx; have h2 := hno4 x hx; clear * - h1 h2; omega)
      have hc1 : C.count 1 = Lb'.length - (Lb'.filter (2 ≤ ·)).length := by
        rw [hC_L', Multiset.replicate_zero, add_zero, Multiset.count_cons_of_ne (by decide),
          Multiset.count_cons_of_ne (by decide), sorted_list_count_one hsb' hb1']
      have hBs := hB.2.1; have hCs := hC.2.1
      clear * - h3u hc1 hsBC hB0 hLc'_sum hcs_b' hcs_c' hcard_tot hd_eq hp6' hsA1 hBs hCs; omega)
  have hres := h1_r2_gc_super_p_corner (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := 4) (W₂ := 4) (V₁ := 3) (V₂ := 3) (w₂ := 3) (v₂ := 1) (c_leaf := 2) (s₂ := 1)
    (rB := 0) (rC := 0) (d_hi := p + (sA - 1))
    (by clear * - hp6_c; omega) le_rfl hsA1 hd_eq rfl rfl (by decide) (by decide) le_rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsb' hsc' hb1' hc1' hble' hcle' hgb' hgc' ⟨1, h1_Lb', by decide⟩ hnot_all_c'
    (Or.inl ⟨1, h1_Lb', by decide⟩) hcard' hbsum' hcsum' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Nat.le_add_right _ _) le_rfl (by clear * - hbsum' hd_eq hsA1; omega) (by clear * - hcsum' hd_eq hsA1; omega)
    (Or.inl (by clear * - hbsum' hd_eq hsA1; omega)) (Or.inl (by clear * - hcsum' hd_eq hsA1; omega))
    (Or.inr (Or.inr ⟨by clear * - hbsum' hd_eq hsA1; omega, by clear * - hcsum' hd_eq hsA1; omega,
      by clear * - hcard' hp6_c; omega⟩)) hlo_p
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, ← hC_L'], by rw [hfz, ← hB_L'], hxyz, htr⟩

/-- Helper: `corner_q4` subcase `V₁ = 4 ∧ V₂ = 3 ∧ W₁ = 3 ∧ rC = 1` (keep second `1` inside `Lc'`, `rB' = rC' = 0`). -/
private lemma h1_2inA_sbc2_corner_q4_v3_rC1
    {d p sA W₂ : ℕ} {B C : Multiset ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ 3)
    (hsb : Lb.Pairwise (· ≤ ·)) (_hsc : Lc.Pairwise (· ≤ ·))
    (hB_L : B = 3 ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 0 1))
    (hC_L : C = 4 ::ₘ 3 ::ₘ (1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ 3) (hcle : ∀ y ∈ Lc, y ≤ 4)
    (hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = 3)) (hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = 4))
    (hgb : maxGapOk (3 - 2) Lb) (hnot_all_b : ∃ x ∈ Lb, x < 3)
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + 0 + 1 = 4 + p - 6)
    (hbsum : Lb.sum + 3 + W₂ + 0 = d) (hcsum : Lc.sum + 4 + 3 + 1 + 1 = d)
    (hB0 : B.count 1 = 0) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hW23' : W₂ = 3 := by clear * - hW23 hW21; omega
  subst hW23'
  rcases exists_sorted_list (1 ::ₘ (Lc : Multiset ℕ)) with ⟨Lc', hLc'_eq, hsc'⟩
  have hC_L' : C = 4 ::ₘ 3 ::ₘ (1 ::ₘ ((Lc' : Multiset ℕ) + Multiset.replicate 0 1)) := by
    rw [hC_L, Multiset.replicate_one, add_comm, Multiset.singleton_add, hLc'_eq, Multiset.replicate_zero, add_zero]
  have h1_Lc' : 1 ∈ Lc' := Multiset.mem_coe.mp (by rw [hLc'_eq]; exact Multiset.mem_cons_self _ _)
  have hLc_sub : ∀ y ∈ Lc, y ∈ Lc' := fun y hy =>
    Multiset.mem_coe.mp (by rw [hLc'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy))
  have hc1' : ∀ y ∈ Lc', 1 ≤ y := fun y hy => by
    have : y ∈ (1 ::ₘ (Lc : Multiset ℕ)) := by rw [← hLc'_eq]; exact Multiset.mem_coe.mpr hy
    rcases Multiset.mem_cons.mp this with rfl | h
    · exact le_rfl
    · exact hc1 y (Multiset.mem_coe.mp h)
  have hcle' : ∀ y ∈ Lc', y ≤ 4 := fun y hy => by
    have : y ∈ (1 ::ₘ (Lc : Multiset ℕ)) := by rw [← hLc'_eq]; exact Multiset.mem_coe.mpr hy
    rcases Multiset.mem_cons.mp this with rfl | h
    · decide
    · exact hcle y (Multiset.mem_coe.mp h)
  have hnot_c1Lc' : ¬ (∀ y ∈ Lc', y = 1 ∨ y = 4) := fun hall => hnot_c1Lc (fun y hy => hall y (hLc_sub y hy))
  have hgc' : maxGapOk (4 - 2) Lc' := maxGapOk_of_not_const1 (by decide) hsc' hc1' hcle' hnot_c1Lc'
  have hLc'_len : Lc'.length = Lc.length + 1 := by
    have h := congrArg Multiset.card hLc'_eq
    simp only [Multiset.coe_card, Multiset.card_cons] at h; exact h
  have hLc'_sum : Lc'.sum = Lc.sum + 1 := by
    have h := congrArg Multiset.sum hLc'_eq
    simp only [Multiset.sum_coe, Multiset.sum_cons] at h; clear * - h; omega
  have hc'_ge2 : 1 ≤ (Lc'.filter (2 ≤ ·)).length := by
    rcases List.length_pos_iff_exists_mem.mp (by clear * - hc_ge2; omega : 0 < (Lc.filter (2 ≤ ·)).length) with ⟨z, hz⟩
    exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr ⟨hLc_sub z (List.mem_filter.mp hz).1, (List.mem_filter.mp hz).2⟩⟩
  have hcard' : Lb.length + Lc'.length + 0 + 0 = p + 4 - 6 := by clear * - hcard hLc'_len hp5; omega
  have hcsum' : Lc'.sum + 4 + 3 + 1 + 0 = d := by clear * - hcsum hLc'_sum; omega
  have hoB0 : Lb.length - (Lb.filter (2 ≤ ·)).length = 0 := by
    rw [hB_L, Multiset.replicate_zero, add_zero, Multiset.count_cons_of_ne (by decide),
      Multiset.count_cons_of_ne (by decide), sorted_list_count_one hsb hb1] at hB0
    exact hB0
  have hoC'1 : 1 ≤ Lc'.length - (Lc'.filter (2 ≤ ·)).length := by
    rw [← sorted_list_count_one hsc' hc1']
    exact Multiset.count_pos.mpr (Multiset.mem_coe.mpr h1_Lc')
  have hLc'_s : Lc'.length ≤ Lc'.sum := by rcases list_sum_sub_len_filter_ge2 hsc' hc1' with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hlo_p := h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 4) (V₂ := 3) (c_leaf := 1) (rB := 0) (rC := 0) (d_hi := p + sA)
    hp5 le_rfl (by decide) hd_eq (by decide) (by decide) (by decide)
    (by decide) le_rfl (by decide) (by decide) le_rfl (by decide) (by decide)
    (fun _ _ h => by clear * - h; omega) (fun _ h => by clear * - h; omega)
    hsb hsc' hb1 hc1' hble hcle' hb_ge2 hc'_ge2 hcard' hbsum hcsum'
    (by clear * - hbsum hd_eq; omega) (by clear * - hcsum' hd_eq; omega)
    (fun hgtB => by
      exfalso
      have hLb2_eq : Lb.filter (fun x => decide (2 ≤ x)) = Lb :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (by
          have hx1 := hb1 x hx
          have hne1 : x ≠ 1 := fun h => by
            subst h; have : 1 ∈ B := by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
            have := Multiset.count_pos.mpr this; clear * - this hB0; omega
          clear * - hx1 hne1; omega))
      rw [hLb2_eq] at hgtB; clear * - hgtB hbsum hd_eq; omega)
    (fun _ => by
      have hMC_gt : Lb.length + 1 ≤ (Lc'.sum - Lc'.length) + 4 - 4 := by
        clear * - hcsum' hd_eq hcard' hp5 hsA1 hLc'_s; omega
      have hkb_le : gcMinK Lb 3 p ≤ Lb.length := (gcMinK_spec (by clear * - hbsum hd_eq; omega)).1
      refine ⟨by clear * - hkb_le hMC_gt; omega, fun heq => by clear * - heq hkb_le hMC_gt; omega⟩)
    (fun hp5' => by
      exfalso
      have hb3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsb hb1 hble
      clear * - hb3 hoB0 hoC'1 hc'_ge2 hbsum hd_eq hcard' hp5' hsA1; omega)
    (by simp only [↓reduceIte]; clear * - hsA1; omega)
    (fun hp6' _ => by
      by_cases h3both : (∃ x ∈ Lb, 3 ≤ x) ∧ (∃ y ∈ Lc', 3 ≤ y)
      · exact Or.inl h3both
      · right; right; refine ⟨?_, rfl⟩
        by_contra hno4; push Not at hno4
        by_cases h3b : ∃ x ∈ Lb, 3 ≤ x
        · have hno3c : ∀ y ∈ Lc', y ≤ 2 := fun y hy => by by_contra hgt; exact h3both ⟨h3b, ⟨y, hy, by clear * - hgt; omega⟩⟩
          have hc2 := list_sum_le_two_len_of_no3 hsc' hc1' hno3c
          have hb3 := list_sum_le_three_sub_one_of_not_c1 hsb hb1 hble hnot_c1Lb
          clear * - hb3 hc2 hoB0 hoC'1 hbsum hcsum' hcard' hd_eq hp6' hsA1; omega
        · have hno3b : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by by_contra hgt; exact h3b ⟨x, hx, by clear * - hgt; omega⟩
          have hb2 := list_sum_le_two_len_of_no3 hsb hb1 hno3b
          have hc3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsc' hc1' (fun y hy => by have := hno4 y hy; clear * - this; omega)
          clear * - hb2 hc3 hoB0 hoC'1 hbsum hcsum' hcard' hd_eq hp6' hsA1; omega)
  have hres := h1_r2_gc_super_p_corner (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 4) (V₂ := 3) (w₂ := 2) (v₂ := 1) (c_leaf := 1) (s₂ := 0)
    (rB := 0) (rC := 0) (d_hi := p + sA)
    hp5 le_rfl (Nat.zero_le sA) hd_eq rfl rfl (by decide) (by decide) le_rfl (by decide)
    le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsb hsc' hb1 hc1' hble hcle' hgb hgc' hnot_all_b ⟨1, h1_Lc', by decide⟩ (Or.inr ⟨1, h1_Lc', by decide⟩)
    hcard' hbsum hcsum' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (Nat.le_add_right _ _) le_rfl (by clear * - hbsum hd_eq; omega) (by clear * - hcsum' hd_eq; omega)
    (Or.inr ⟨rfl, by clear * - hbsum hd_eq; omega, hb_ge2⟩)
    (Or.inl (by clear * - hcsum' hd_eq; omega))
    (Or.inr (Or.inl (by clear * - hcsum' hd_eq; omega))) hlo_p
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, ← hB_L], by rw [hfz, ← hC_L'], hxyz, htr⟩

/-- Helper: `corner_q4` remaining `GC_SUPER` branch (`hrem_ok`). -/
private lemma h1_2inA_sbc2_corner_q4_rem
    {d p sA W₁ W₂ V₁ V₂ rB rC : ℕ} {B C : Multiset ℕ} {Lb Lc : List ℕ}
    (hd12 : 12 ≤ d) (hp5 : 5 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hWle4 : W₁ ≤ 4) (hVle4 : V₁ ≤ 4)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (hr_tot : rB + rC = 1) (hrC_info : rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hB_L : B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1))
    (hC_L : C = V₁ ::ₘ V₂ ::ₘ (1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = W₁)) (hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = V₁))
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = 4 + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h1_counts : B.count 1 = (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      C.count 1 = (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC)
    (hrem_ok : (V₂ = 3 ∧ ¬ (V₁ = 4 ∧ W₁ = 3 ∧ rC = 1)) ∨
      (V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 4 ∧ W₂ = 4 ∧ 1 ≤ sA ∧ rC = 1) ∨
      (V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 3 ∧ rC = 0)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d_hi := min (p + sA) (Lc.sum + (V₁ - 1))
  have hd_hi_lo : p ≤ d_hi := by
    simp only [d_hi, le_min_iff]; refine ⟨Nat.le_add_right _ _, ?_⟩
    rcases hrem_ok with ⟨hV23', _⟩ | ⟨hV14, hV24, _, _, hsA1, hrC1⟩ | ⟨hV14, hV24, _, hrC0⟩
    · clear * - hcsum hd_eq hV23' hr_tot hV3; omega
    · clear * - hcsum hd_eq hV14 hV24 hsA1 hrC1; omega
    · clear * - hcsum hd_eq hV14 hV24 hrC0; omega
  have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := by
    have h1 : d_hi ≤ p + sA := min_le_left _ _
    rcases hrem_ok with ⟨hV23', _⟩ | ⟨_, _, hW14, hW24, _, _⟩ | ⟨_, _, hW13, hrC0⟩
    · clear * - h1 hbsum hd_eq hW21 hWle4 hr_tot hW3; omega
    · clear * - h1 hbsum hd_eq hW14 hW24 hr_tot; omega
    · clear * - h1 hbsum hd_eq hW13 hW21 hr_tot hrC0; omega
  have hhi_tbp : Lb.sum + W₁ - d_hi ≤ W₁ - 1 := by
    rcases hrem_ok with ⟨hV23', hnot_v3⟩ | ⟨hV14, hV24, hW14, hW24, _, hrC1⟩ | ⟨hV14, hV24, hW13, hrC0⟩
    · rw [show d_hi = p + sA from min_eq_left (by clear * - hcsum hd_eq hV23' hr_tot hV3; omega)]
      clear * - hbsum hd_eq hW23 hW3 hV3 hWV7 hWle4 hVle4 hr_tot hnot_v3; omega
    · rw [show d_hi = Lc.sum + (V₁ - 1) from min_eq_right (by clear * - hcsum hd_eq hV14 hV24 hrC1; omega)]
      clear * - hbsum hcsum hW14 hW24 hV14 hV24 hr_tot hrC1; omega
    · rw [show d_hi = p + sA from min_eq_left (by clear * - hcsum hd_eq hV14 hV24 hrC0; omega)]
      clear * - hbsum hd_eq hW13 hW23 hr_tot hrC0; omega
  have hhi_tcp : Lc.sum + V₁ - d_hi ≤ V₁ - 1 := by
    rcases hrem_ok with ⟨hV23', _⟩ | ⟨hV14, hV24, _, _, _, hrC1⟩ | ⟨hV14, hV24, _, hrC0⟩
    · rw [show d_hi = p + sA from min_eq_left (by clear * - hcsum hd_eq hV23' hr_tot hV3; omega)]
      clear * - hcsum hd_eq hV23' hV3; omega
    · rw [show d_hi = Lc.sum + (V₁ - 1) from min_eq_right (by clear * - hcsum hd_eq hV14 hV24 hrC1; omega)]
      clear * - hV3; omega
    · rw [show d_hi = p + sA from min_eq_left (by clear * - hcsum hd_eq hV14 hV24 hrC0; omega)]
      clear * - hcsum hd_eq hV14 hV24 hrC0; omega
  have hhi_both : (Lb.sum + W₁ - d_hi ≤ W₁ - 2) ∨ (Lc.sum + V₁ - d_hi ≤ V₁ - 2) ∨
      (Lb.sum + W₁ - d_hi ≤ W₁ - 1 ∧ Lc.sum + V₁ - d_hi ≤ V₁ - 1 ∧ p - 2 ≤ Lb.length + Lc.length) := by
    rcases hrem_ok with ⟨hV23', _⟩ | ⟨hV14, hV24, _, _, _, hrC1⟩ | ⟨hV14, hV24, _, hrC0⟩
    · have hd_eq_sA : d_hi = p + sA := min_eq_left (by clear * - hcsum hd_eq hV23' hr_tot hV3; omega)
      rw [hd_eq_sA]
      by_cases hV4 : V₁ = 4
      · right; left; clear * - hcsum hd_eq hV23' hV4; omega
      · by_cases hrC1 : rC = 1
        · right; left; clear * - hcsum hd_eq hV23' hV3 hrC1; omega
        · left; clear * - hbsum hd_eq hW23 hW3 hV3 hWV7 hWle4 hVle4 hV4 hr_tot hrC1; omega
    · right; left
      rw [show d_hi = Lc.sum + (V₁ - 1) from min_eq_right (by clear * - hcsum hd_eq hV14 hV24 hrC1; omega)]
      clear * - hV14; omega
    · right; left
      rw [show d_hi = p + sA from min_eq_left (by clear * - hcsum hd_eq hV14 hV24 hrC0; omega)]
      clear * - hcsum hd_eq hV14 hV24 hrC0; omega
  have hLb_s : Lb.length ≤ Lb.sum := by rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hLc_s : Lc.length ≤ Lc.sum := by rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hlo_p := h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := W₁) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂) (c_leaf := 1) (rB := rB) (rC := rC) (d_hi := d_hi)
    hp5 le_rfl (by decide) hd_eq hW3 hV3 hWV7 hW23 hW21 hV23 hV21 le_rfl (by decide) (by clear * - hr_tot; omega)
    (fun _ _ _ => hr_tot) (fun _ h => by clear * - h; omega)
    hsb hsc hb1 hc1 hble hcle hb_ge2 hc_ge2 (by clear * - hcard; omega) hbsum hcsum
    (le_trans hd_hi_lo hd_hi_b) (le_trans hd_hi_lo (min_le_right _ _))
    (fun hgtB => by
      rcases hrem_ok with ⟨hV23', _⟩ | ⟨hV14, hV24, hW14, hW24, hsA1, hrC1⟩ | ⟨hV14, hV24, hW13, hrC0⟩
      · have hMB_ge : Lc.length ≤ (Lb.sum - Lb.length) + W₁ - 4 := by
          clear * - hbsum hd_eq hcard hW21 hWle4 hr_tot hW3 hLb_s; omega
        have hkc_le : gcMinK Lc V₁ p ≤ Lc.length := (gcMinK_spec (le_trans hd_hi_lo (min_le_right _ _))).1
        refine ⟨by clear * - hkc_le hMB_ge; omega, fun heq => ?_⟩
        rw [show gcMinK Lc V₁ p = Lc.length by clear * - heq hkc_le hMB_ge; omega, maxSum_length]
        by_cases hrC1 : rC = 1
        · have ⟨_, hsA1⟩ := hrC_info hrC1; clear * - hcsum hd_eq hV23' hrC1 hsA1 hV3; omega
        · clear * - hcsum hd_eq hV23' hr_tot hrC1 hV3; omega
      · exfalso
        have ⟨hB0, _⟩ := hrC_info hrC1
        have hfeq : Lb.filter (fun x => decide (2 ≤ x)) = Lb :=
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (by
            have hx1 := hb1 x hx
            have hne1 : x ≠ 1 := fun h => by
              subst h; have : 1 ∈ B := by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
              have := Multiset.count_pos.mpr this; clear * - this hB0; omega
            clear * - hx1 hne1; omega))
        rw [hfeq] at hgtB; clear * - hgtB hbsum hd_eq hW14 hW24 hr_tot hrC1 hsA1; omega
      · have hMB_ge : Lc.length + 1 ≤ (Lb.sum - Lb.length) + W₁ - 4 := by
          clear * - hbsum hd_eq hcard hW13 hW21 hr_tot hrC0 hLb_s; omega
        have hkc_le : gcMinK Lc V₁ p ≤ Lc.length := (gcMinK_spec (le_trans hd_hi_lo (min_le_right _ _))).1
        refine ⟨by clear * - hkc_le hMB_ge; omega, fun heq => by clear * - heq hkc_le hMB_ge; omega⟩)
    (fun _ => by
      have hMC_ge : Lb.length ≤ (Lc.sum - Lc.length) + V₁ - 4 := by
        rcases hrem_ok with ⟨hV23', _⟩ | ⟨hV14, hV24, _, _, hsA1, hrC1⟩ | ⟨hV14, hV24, _, hrC0⟩
        · by_cases hrC1 : rC = 1
          · have ⟨_, hsA1⟩ := hrC_info hrC1; clear * - hcsum hd_eq hcard hV23' hr_tot hrC1 hsA1 hV3 hLc_s; omega
          · clear * - hcsum hd_eq hcard hV23' hr_tot hrC1 hV3 hLc_s; omega
        · clear * - hcsum hd_eq hcard hV14 hV24 hsA1 hr_tot hrC1 hLc_s; omega
        · clear * - hcsum hd_eq hcard hV14 hV24 hr_tot hrC0 hLc_s; omega
      have hkb_le : gcMinK Lb W₁ p ≤ Lb.length := (gcMinK_spec (le_trans hd_hi_lo hd_hi_b)).1
      refine ⟨by clear * - hkb_le hMC_ge; omega, fun heq => ?_⟩
      rw [show gcMinK Lb W₁ p = Lb.length by clear * - heq hkb_le hMC_ge; omega, maxSum_length]
      rcases hrem_ok with ⟨hV23', _⟩ | ⟨_, _, hW14, hW24, hsA1, hrC1⟩ | ⟨_, _, hW13, hrC0⟩
      · by_cases hW4r1 : W₂ = 4 ∧ rB = 1 ∧ sA = 0
        · exfalso; clear * - heq hkb_le hcsum hd_eq hcard hV23' hr_tot hW4r1 hV3 hLc_s; omega
        · clear * - hbsum hd_eq hW21 hWle4 hr_tot hW3 hW4r1; omega
      · clear * - hbsum hd_eq hW14 hW24 hsA1 hr_tot hrC1; omega
      · clear * - hbsum hd_eq hW13 hW21 hr_tot hrC0; omega)
    (fun hp5' => by
      have hWV8 : W₁ = 4 ∧ V₁ = 4 := by
        by_contra hne
        have h7 : W₁ + V₁ = 7 := by clear * - hne hW3 hV3 hWV7 hWle4 hVle4; omega
        have hBu := list_sum_le_mul_sub_ones (by clear * - hW3; omega) hsb hb1 hble
        have hCu := list_sum_le_mul_sub_ones (by clear * - hV3; omega) hsc hc1 hcle
        by_cases hW4 : W₁ = 4
        · have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
          rw [hW4] at hBu; rw [hV3'] at hCu
          clear * - hBu hCu hbsum hcsum hcard hd_eq hp5' hd12 h1_counts hsBC hW4 hV3' hW21 hV21 hr_tot; omega
        · have hW3' : W₁ = 3 := by clear * - hW4 hW3 hWle4; omega
          have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
          rw [hW3'] at hBu; rw [hV4] at hCu
          clear * - hBu hCu hbsum hcsum hcard hd_eq hp5' hd12 h1_counts hsBC hW3' hV4 hW21 hV21 hr_tot; omega
      refine ⟨hWV8.1, hWV8.2, ?_⟩
      by_contra hno3'; push Not at hno3'
      have h9 := h1_no3_both_ge9 (by clear * - hp5'; omega) hd_eq hW21 hV21 hsb hsc hb1 hc1
        (fun x hx => by have := hno3'.1 x hx; clear * - this; omega)
        (fun y hy => by have := hno3'.2 y hy; clear * - this; omega)
        (by clear * - hcard; omega) hbsum hcsum h3sum
      clear * - h9 hWV8; omega)
    (by simpa using h3sum)
    (fun hp6' h7 => by
      by_cases h3both : (∃ x ∈ Lb, 3 ≤ x) ∧ (∃ y ∈ Lc, 3 ≤ y)
      · exact Or.inl h3both
      · have hno3 : (∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2) := by
          by_cases h3b : ∃ x ∈ Lb, 3 ≤ x
          · right; intro y hy; by_contra hgt; exact h3both ⟨h3b, ⟨y, hy, by clear * - hgt; omega⟩⟩
          · left; intro x hx; by_contra hgt; exact h3b ⟨x, hx, by clear * - hgt; omega⟩
        have hsA0' : sA = 0 → 1 ≤ (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
            1 ≤ (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC := fun h => by
          have := hsA0 h; clear * - this h1_counts; omega
        by_cases hW4 : W₁ = 4
        · have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
          right; left; refine ⟨?_, hW4⟩
          by_contra hno4; push Not at hno4
          rcases hno3 with hno3b | hno3c
          · have hb2 := list_sum_le_two_len_of_no3 hsb hb1 hno3b
            have hc3 := list_sum_le_three_sub_one_of_not_c1 hsc hc1 (fun y hy => by have := hcle y hy; clear * - this hV3'; omega)
              (fun hall => hnot_c1Lc (fun y hy => by rw [hV3']; exact hall y hy))
            clear * - hb2 hc3 hbsum hcsum hcard hd_eq hp6' h3sum hsA0' hW4 hV3' hW21 hV21 hr_tot; omega
          · have hc2 := list_sum_le_two_len_of_no3 hsc hc1 hno3c
            have hb3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsb hb1 (fun x hx => by have := hno4 x hx; clear * - this; omega)
            clear * - hb3 hc2 hbsum hcsum hcard hd_eq hp6' h3sum hsA0' hW4 hV3' hW21 hV21 hr_tot; omega
        · have hW3' : W₁ = 3 := by clear * - hW4 hW3 hWle4; omega
          have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
          right; right; refine ⟨?_, hV4⟩
          by_contra hno4; push Not at hno4
          rcases hno3 with hno3b | hno3c
          · have hb2 := list_sum_le_two_len_of_no3 hsb hb1 hno3b
            have hc3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsc hc1 (fun y hy => by have := hno4 y hy; clear * - this; omega)
            clear * - hb2 hc3 hbsum hcsum hcard hd_eq hp6' h3sum hsA0' hW3' hV4 hW21 hV21 hr_tot; omega
          · have hc2 := list_sum_le_two_len_of_no3 hsc hc1 hno3c
            have hb3 := list_sum_le_three_sub_one_of_not_c1 hsb hb1 (fun x hx => by have := hble x hx; clear * - this hW3'; omega)
              (fun hall => hnot_c1Lb (fun x hx => by rw [hW3']; exact hall x hx))
            clear * - hb3 hc2 hbsum hcsum hcard hd_eq hp6' h3sum hsA0' hW3' hV4 hW21 hV21 hr_tot; omega)
  have hres := h1_r2_gc_super_p_corner (d := d) (p := p) (q := 4) (sA := sA)
    (W₁ := W₁) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂) (w₂ := 2) (v₂ := 1) (c_leaf := 1) (s₂ := 0)
    (rB := rB) (rC := rC) (d_hi := d_hi)
    hp5 le_rfl (Nat.zero_le sA) hd_eq rfl rfl (by decide) (by clear * - hW23; omega) le_rfl
    (by clear * - hV23; omega) le_rfl (by decide) (by clear * - hW23 hV23; omega) hW3 hV3 hWV7
    (by clear * - hr_tot; omega)
    hsb hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2
    (by clear * - hcard; omega) hbsum hcsum (Or.inl (by clear * - hr_tot; omega))
    hd_hi_lo (min_le_left _ _) hd_hi_b (min_le_right _ _)
    (Or.inl hhi_tbp) (Or.inl hhi_tcp) hhi_both hlo_p
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, ← hB_L], by rw [hfz, ← hC_L], hxyz, htr⟩

/-- Helper: `h1_2inA_generic_sbc2` Corner 1 (`q = 4 ∧ W₁ ≤ 4 ∧ V₁ ≤ 4`). -/
private lemma h1_2inA_sbc2_corner_q4
    {d p sA W₁ W₂ V₁ V₂ rB rC : ℕ} {B C B_rem C_rem C_rem1 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd12 : 12 ≤ d) (hp5 : 5 ≤ p) (hd_eq : p + 4 + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hCr3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hB_eq : B = W₁ ::ₘ W₂ ::ₘ B_rem) (hC_eq : C = V₁ ::ₘ V₂ ::ₘ C_rem)
    (h1_Crem : 1 ∈ C_rem) (hC_rem_eq : 1 ::ₘ C_rem1 = C_rem)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hWle4 : W₁ ≤ 4) (hVle4 : V₁ ≤ 4)
    (hB_le : ∀ x ∈ B_rem, x ≤ W₂) (hB_le_all : ∀ x ∈ B, x ≤ W₁) (hC_le_all : ∀ y ∈ C, y ≤ V₁)
    (hW1_mem : W₁ ∈ B) (hV1_mem : V₁ ∈ C)
    (hB_ge2_rem : 1 ≤ (B_rem.filter (2 ≤ ·)).card) (hC_ge2_rem : 1 ≤ (C_rem.filter (2 ≤ ·)).card)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1B : ¬ (∃ W : ℕ, ∀ x ∈ B, x = 1 ∨ x = W))
    (hnot_c1C : ¬ (∃ V : ℕ, ∀ y ∈ C, y = 1 ∨ y = V))
    (hsp2_raw : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hr_tot : rB + rC = 1) (hrC_info : rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hB_L : B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1))
    (hC_L : C = V₁ ::ₘ V₂ ::ₘ (1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = W₁)) (hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = V₁))
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = 4 + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h1_counts : B.count 1 = (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      C.count 1 = (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hnot_c1B; have _ := hB_ge2_rem
  by_cases hpb1 : V₁ = 4 ∧ V₂ = 4 ∧ (2 ≤ B.count 3 ∧ 3 ≤ (B.filter (3 ≤ ·)).card)
  · rcases hpb1 with ⟨hV14, hV24, hB3c, hBr3_3⟩
    have h3_1 : 3 ∈ B := Multiset.count_pos.mp (by clear * - hB3c; omega)
    have h3_2 : 3 ∈ B.erase 3 := by rw [← Multiset.count_pos, Multiset.count_erase_self]; clear * - hB3c; omega
    set B' := (B.erase 3).erase 3
    have hB'_eq : 3 ::ₘ 3 ::ₘ B' = B := by rw [Multiset.cons_erase h3_2, Multiset.cons_erase h3_1]
    have hB'_3 : ∃ w ∈ B', 3 ≤ w := by
      have hf : (B'.filter (3 ≤ ·)).card + 2 = (B.filter (3 ≤ ·)).card := by rw [← hB'_eq]; simp
      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B'.filter (3 ≤ ·)).card by clear * - hf hBr3_3; omega)) with ⟨w, hw⟩
      exact ⟨w, (Multiset.mem_filter.mp hw).1, (Multiset.mem_filter.mp hw).2⟩
    have hres := h1_r2_pb_q4 (d := d) (p := p) (sA := sA) (V₁ := 4) (V₂ := 4) (B' := B') (C' := C_rem1)
      (by clear * - hp5; omega) hd_eq le_rfl le_rfl
      (fun x hx => hB.1 x (by rw [← hB'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
      (fun y hy => hC.1 y (by rw [hC_eq, ← hC_rem_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
      hB'_3
      (by have hcB : B.card = B'.card + 2 := by rw [← hB'_eq]; simp only [Multiset.card_cons]
          have hcC : C.card = C_rem1.card + 3 := by rw [hC_eq, ← hC_rem_eq]; simp only [Multiset.card_cons]
          clear * - hcard_tot hcB hcC hd_eq; omega)
      (by have hsB : B.sum = 3 + 3 + B'.sum := by rw [← hB'_eq]; simp only [Multiset.sum_cons]; clear * -; omega
          rw [← hsB, hB.2.1])
      (by have hsC : C.sum = 4 + 4 + 1 + C_rem1.sum := by rw [hC_eq, ← hC_rem_eq, hV14, hV24]; simp only [Multiset.sum_cons]; clear * -; omega
          rw [← hsC, hC.2.1])
      (Or.inl rfl)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy, hB'_eq], by rw [hfz, hC_eq, ← hC_rem_eq, hV14, hV24], hxyz, htr⟩
  · by_cases hpb2 : V₁ = 4 ∧ V₂ = 4 ∧ (4 ∈ B ∧ 2 ∈ B)
    · rcases hpb2 with ⟨hV14, hV24, h4B, h2B⟩
      have h2_er : 2 ∈ B.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h2B
      set B' := (B.erase 4).erase 2
      have hB'_eq : 4 ::ₘ 2 ::ₘ B' = B := by rw [Multiset.cons_erase h2_er, Multiset.cons_erase h4B]
      have hB'_3 : ∃ w ∈ B', 3 ≤ w := by
        have hf : (B'.filter (3 ≤ ·)).card + 1 = (B.filter (3 ≤ ·)).card := by rw [← hB'_eq]; simp
        rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B'.filter (3 ≤ ·)).card by clear * - hf hBr3; omega)) with ⟨w, hw⟩
        exact ⟨w, (Multiset.mem_filter.mp hw).1, (Multiset.mem_filter.mp hw).2⟩
      have hres := h1_r2_pb_q4_42 (d := d) (p := p) (sA := sA) (V₁ := 4) (V₂ := 4) (B' := B') (C' := C_rem1)
        (by clear * - hp5; omega) hd_eq le_rfl le_rfl
        (fun x hx => hB.1 x (by rw [← hB'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
        (fun y hy => hC.1 y (by rw [hC_eq, ← hC_rem_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
        hB'_3
        (by have hcB : B.card = B'.card + 2 := by rw [← hB'_eq]; simp only [Multiset.card_cons]
            have hcC : C.card = C_rem1.card + 3 := by rw [hC_eq, ← hC_rem_eq]; simp only [Multiset.card_cons]
            clear * - hcard_tot hcB hcC hd_eq; omega)
        (by have hsB : B.sum = 4 + 2 + B'.sum := by rw [← hB'_eq]; simp only [Multiset.sum_cons]; clear * -; omega
            rw [← hsB, hB.2.1])
        (by have hsC : C.sum = 4 + 4 + 1 + C_rem1.sum := by rw [hC_eq, ← hC_rem_eq, hV14, hV24]; simp only [Multiset.sum_cons]; clear * -; omega
            rw [← hsC, hC.2.1])
        (Or.inl rfl)
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, hfx, by rw [hfy, hB'_eq], by rw [hfz, hC_eq, ← hC_rem_eq, hV14, hV24], hxyz, htr⟩
    · by_cases hpb2_sw : W₁ = 4 ∧ W₂ = 4 ∧ 1 ∈ B ∧ (4 ∈ C ∧ 2 ∈ C)
      · rcases hpb2_sw with ⟨hW14, hW24, h1B, h4C, h2C⟩
        have h2_er : 2 ∈ C.erase 4 := (Multiset.mem_erase_of_ne (by decide)).mpr h2C
        set C' := (C.erase 4).erase 2
        have hC'_eq : 4 ::ₘ 2 ::ₘ C' = C := by rw [Multiset.cons_erase h2_er, Multiset.cons_erase h4C]
        have hC'_3 : ∃ w ∈ C', 3 ≤ w := by
          have hf : (C'.filter (3 ≤ ·)).card + 1 = (C.filter (3 ≤ ·)).card := by rw [← hC'_eq]; simp
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (C'.filter (3 ≤ ·)).card by clear * - hf hCr3; omega)) with ⟨w, hw⟩
          exact ⟨w, (Multiset.mem_filter.mp hw).1, (Multiset.mem_filter.mp hw).2⟩
        have h1_Brem : 1 ∈ B_rem := by
          rw [hB_eq, hW14, hW24] at h1B
          rcases Multiset.mem_cons.mp h1B with h | h
          · clear * - h; omega
          · rcases Multiset.mem_cons.mp h with h | h
            · clear * - h; omega
            · exact h
        set B_rem1 := B_rem.erase 1
        have hB_rem_eq : 1 ::ₘ B_rem1 = B_rem := Multiset.cons_erase h1_Brem
        have hres := h1_r2_pb_q4_42 (d := d) (p := p) (sA := sA) (V₁ := 4) (V₂ := 4) (B' := C') (C' := B_rem1)
          (by clear * - hp5; omega) hd_eq le_rfl le_rfl
          (fun x hx => hC.1 x (by rw [← hC'_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
          (fun y hy => hB.1 y (by rw [hB_eq, ← hB_rem_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
          hC'_3
          (by have hcC : C.card = C'.card + 2 := by rw [← hC'_eq]; simp only [Multiset.card_cons]
              have hcB : B.card = B_rem1.card + 3 := by rw [hB_eq, ← hB_rem_eq]; simp only [Multiset.card_cons]
              clear * - hcard_tot hcB hcC hd_eq; omega)
          (by have hsC : C.sum = 4 + 2 + C'.sum := by rw [← hC'_eq]; simp only [Multiset.sum_cons]; clear * -; omega
              rw [← hsC, hC.2.1])
          (by have hsB : B.sum = 4 + 4 + 1 + B_rem1.sum := by rw [hB_eq, ← hB_rem_eq, hW14, hW24]; simp only [Multiset.sum_cons]; clear * -; omega
              rw [← hsB, hB.2.1])
          (Or.inl rfl)
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, hC'_eq], by rw [hfz, hB_eq, ← hB_rem_eq, hW14, hW24], hxyz, htr⟩
      · by_cases h332 : V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 3 ∧ rC = 1
        · rcases h332 with ⟨rfl, rfl, rfl, hrC1⟩
          have ⟨hB0, hsA1⟩ := hrC_info hrC1
          exact h1_2inA_sbc2_corner_q4_332 hd_eq hB hC hB_eq hC_eq h1_Crem hW23 hW21 hB_le_all hC_le_all
            hC_ge2_rem hsBC hcard_tot hnot_c1C hB_L hb1 hnot_all_b hB0 hsA1 (fun h => hpb1 ⟨rfl, rfl, h⟩)
        · by_cases hv3_rC1 : V₁ = 4 ∧ V₂ = 3 ∧ W₁ = 3 ∧ rC = 1
          · rcases hv3_rC1 with ⟨rfl, rfl, rfl, hrC1⟩
            have ⟨hB0, hsA1⟩ := hrC_info hrC1
            have hrB0 : rB = 0 := by clear * - hr_tot hrC1; omega
            subst hrB0; subst hrC1
            exact h1_2inA_sbc2_corner_q4_v3_rC1 hp5 hd_eq hW23 hW21 hsb hsc hB_L hC_L hb1 hc1 hble hcle
              hnot_c1Lb hnot_c1Lc hgb hnot_all_b hb_ge2 hc_ge2 hcard hbsum hcsum hB0 hsA1
          · have hrem_ok : (V₂ = 3 ∧ ¬ (V₁ = 4 ∧ W₁ = 3 ∧ rC = 1)) ∨
                (V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 4 ∧ W₂ = 4 ∧ 1 ≤ sA ∧ rC = 1) ∨
                (V₁ = 4 ∧ V₂ = 4 ∧ W₁ = 3 ∧ rC = 0) := by
              by_cases hV23' : V₂ = 3
              · exact Or.inl ⟨hV23', fun ⟨h1, h2, h3⟩ => hv3_rC1 ⟨h1, hV23', h2, h3⟩⟩
              · have hV14 : V₁ = 4 := by clear * - hV23' hV23 hV21 hVle4; omega
                have hV24 : V₂ = 4 := by clear * - hV23' hV23 hV21 hVle4; omega
                by_cases hW13 : W₁ = 3
                · have hrC0 : rC = 0 := by by_contra hne; exact h332 ⟨hV14, hV24, hW13, by clear * - hne hr_tot; omega⟩
                  exact Or.inr (Or.inr ⟨hV14, hV24, hW13, hrC0⟩)
                · have hW14 : W₁ = 4 := by clear * - hW13 hW3 hWle4; omega
                  have hW24 : W₂ = 4 := by
                    by_contra hne; have hW23' : W₂ = 3 := by clear * - hne hW23 hW21 hW14; omega
                    have h4B : 4 ∈ B := by rw [← hW14]; exact hW1_mem
                    by_cases h2B : 2 ∈ B
                    · exact hpb2 ⟨hV14, hV24, h4B, h2B⟩
                    · rcases List.length_pos_iff_exists_mem.mp (by clear * - hb_ge2; omega : 0 < (Lb.filter (2 ≤ ·)).length) with ⟨z, hz⟩
                      have hz_m := (List.mem_filter.mp hz).1
                      have hz2 := of_decide_eq_true (List.mem_filter.mp hz).2
                      have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
                        multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
                      have hzB : z ∈ B_rem := by rw [hEq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hz_m))
                      have hz_le3 : z ≤ 3 := by have := hB_le z hzB; clear * - this hW23'; omega
                      have hz3 : z = 3 := by
                        by_contra hne3; have : z = 2 := by clear * - hne3 hz2 hz_le3; omega
                        subst this; exact h2B (by rw [hB_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hzB))
                      subst hz3
                      have h3c : 2 ≤ B.count 3 := by
                        rw [hB_eq, hW14, hW23', Multiset.count_cons_of_ne (by decide), Multiset.count_cons_self]
                        exact Nat.succ_le_succ (Multiset.count_pos.mpr hzB)
                      have h3f : 3 ≤ (B.filter (3 ≤ ·)).card := by
                        rw [hB_eq, hW14, hW23', Multiset.filter_cons_of_pos _ (by decide),
                          Multiset.filter_cons_of_pos _ (by decide), Multiset.card_cons, Multiset.card_cons]
                        have h1f : 1 ≤ (B_rem.filter (3 ≤ ·)).card :=
                          le_trans (Multiset.one_le_count_iff_mem.mpr (Multiset.mem_filter.mpr ⟨hzB, le_rfl⟩))
                            (Multiset.count_le_card _ _)
                        clear * - h1f; omega
                      exact hpb1 ⟨hV14, hV24, h3c, h3f⟩
                  have h2B_no : 2 ∉ B := fun h2B => hpb2 ⟨hV14, hV24, by rw [← hW14]; exact hW1_mem, h2B⟩
                  have h2C : 2 ∈ C := by
                    rcases hsp2_raw with ⟨x, hx, hx2, hxw⟩ | ⟨y, hy, hy2, hyv⟩
                    · exfalso
                      have hx_eq2 : x = 2 := by clear * - hx2 hxw hW14; omega
                      subst hx_eq2; exact h2B_no hx
                    · have hy_eq2 : y = 2 := by clear * - hy2 hyv hV14; omega
                      subst hy_eq2; exact hy
                  have h1B_no : 1 ∉ B := fun h1B => hpb2_sw ⟨hW14, hW24, h1B, by rw [← hV14]; exact hV1_mem, h2C⟩
                  have hrC1 : rC = 1 := by
                    by_contra h0; have hrB1 : rB = 1 := by clear * - h0 hr_tot; omega
                    exact h1B_no (by rw [hB_L, hrB1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩)))))
                  exact Or.inr (Or.inl ⟨hV14, hV24, hW14, hW24, (hrC_info hrC1).2, hrC1⟩)
            exact h1_2inA_sbc2_corner_q4_rem hd12 hp5 hd_eq hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hWle4 hVle4
              hsBC hsA0 hr_tot hrC_info hsb hsc hB_L hC_L hb1 hc1 hble hcle hnot_c1Lb hnot_c1Lc
              hgb hgc hnot_all_b hnot_all_c hsp2 hb_ge2 hc_ge2 hcard hbsum hcsum h1_counts h3sum hrem_ok

/-- Helper: `corner43` `hi` + `hright_ok` at `d_hi = p + sA` for `q ∈ {5, 6, 7}`. -/
private lemma h1_2inA_sbc2_corner43_hi
    {d p q sA W₁ W₂ V₁ V₂ rB rC : ℕ} {B : Multiset ℕ} {Lb Lc : List ℕ}
    (hq567 : q = 5 ∨ q = 6 ∨ q = 7) (hqp : q ≤ p) (hp6 : 6 ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7' : W₁ + V₁ = 7)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_tot : rB + rC = 1) (hrC_info : rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h1_counts : B.count 1 = (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      True)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC)
    (hq7_ok : q = 7 → (W₁ = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨ (V₁ = 4 ∧ ∀ x ∈ Lb, x ≤ 2)) :
    let d_hi := p + sA
    p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = p - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨ minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (p < d_hi ∧ p - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) := by
  have _ := hcle
  intro d_hi
  have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := by clear * - hbsum hd_eq hq567 hW21 hWV7' hW3 hV3 hr_tot; omega
  have hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1) := by clear * - hcsum hd_eq hq567 hV21 hWV7' hW3 hV3 hr_tot; omega
  set tbp := Lb.sum + W₁ - d_hi
  set tcp := Lc.sum + V₁ - d_hi
  have htb_def : tbp + d_hi = Lb.sum + W₁ := by clear * - hd_hi_b hW3; omega
  have htc_def : tcp + d_hi = Lc.sum + V₁ := by clear * - hd_hi_c hV3; omega
  have htbp_eq : tbp + W₂ + rB = q + 2 := by clear * - hbsum hd_eq hd_hi_b hW3; omega
  have htcp_eq : tcp + V₂ + rC = q + 1 := by clear * - hcsum hd_eq hd_hi_c hV3; omega
  have htbp_hi : tbp ≤ Lb.sum + (W₁ - 1) := by clear * - hd_hi_b hp6 hW3; omega
  have htcp_hi : tcp ≤ Lc.sum + (V₁ - 1) := by clear * - hd_hi_c hp6 hV3; omega
  have h1_sp : gcMinK Lb W₁ tbp ≤ Lb.length := (gcMinK_spec htbp_hi).1
  have h2_sp : gcMinK Lc V₁ tcp ≤ Lc.length := (gcMinK_spec htcp_hi).1
  by_cases hq7 : q = 7
  · subst hq7
    have hrC_le_sA : rC ≤ sA := by
      by_cases h : rC = 1
      · have := (hrC_info h).2; clear * - h this; omega
      · clear * - h hr_tot; omega
    rcases hq7_ok rfl with ⟨hW4, hno3c⟩ | ⟨hV4, hno3b⟩
    · have hV3' : V₁ = 3 := by clear * - hW4 hWV7'; omega
      have h3b : ∃ x ∈ Lb, 3 ≤ x := by
        by_contra hno3b'; push Not at hno3b'
        have := h1_no3_both_ge9 (by clear * - hp6; omega) hd_eq hW21 hV21 hsb hsc hb1 hc1
          (fun x hx => by have := hno3b' x hx; clear * - this; omega) hno3c (by clear * - hcard; omega) hbsum hcsum h3sum
        clear * - this hWV7'; omega
      rcases h3b with ⟨x, hx, hx3⟩
      have hkb1 : gcMinK Lb W₁ tbp ≤ 1 := by
        have hms1 := maxSum_one_ge_of_mem hsb hx
        by_contra hgt
        have := (gcMinK_spec htbp_hi).2.2 1 (by clear * - hgt; omega)
        clear * - this hms1 hx3 htbp_eq hW4 hW23; omega
      have hLc2_ge2 : 2 ≤ (Lc.filter (2 ≤ ·)).length := by
        have h2c := list_sum_le_two_len_of_no3 hsc hc1 hno3c
        have hbl : 1 ≤ Lb.length := le_trans hb_ge2 (List.length_filter_le _ _)
        clear * - h2c hcsum hd_eq hcard hr_tot hrC_le_sA hV3' hV21 hbl; omega
      have hkc2 : gcMinK Lc V₁ tcp ≤ 2 := by
        rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, _, _, hLc2_s⟩
        have ht2 : tcp ≤ (Lc.filter (2 ≤ ·)).sum + (V₁ - 1) := by clear * - htcp_eq hV3' hV23 hLc2_s hLc2_ge2; omega
        apply gcMinK_le_of_c3 hsc hc1 ht2 hLc2_ge2; clear * - htcp_eq hV3' hV23; omega
      have hhi : p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
        change p - 3 ≤ (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp)
        clear * - hkb1 hkc2 h1_sp h2_sp hcard hr_tot hqp; omega
      refine ⟨hhi, fun heq => Or.inr (Or.inl ?_)⟩
      change (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp) = p - 3 at heq
      have hkc_eq2 : gcMinK Lc V₁ tcp = 2 := by clear * - heq hkb1 hkc2 h1_sp h2_sp hcard hr_tot hqp; omega
      have hmax : gcMaxK Lc V₁ d_hi = Lc.length - 2 := by change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc_eq2]
      rw [hmax]
      have hcm := minSum_add_maxSum_compl Lc (k := Lc.length - 2) (Nat.sub_le _ _)
      have hlen2 : 2 ≤ Lc.length := le_trans hLc2_ge2 (List.length_filter_le _ _)
      rw [show Lc.length - (Lc.length - 2) = 2 by clear * - hlen2; omega] at hcm
      rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, _, _, hLc2_s⟩
      have ht2 : tcp ≤ (Lc.filter (2 ≤ ·)).sum + (V₁ - 1) := by clear * - htcp_eq hV3' hV23 hLc2_s hLc2_ge2; omega
      have heqC := gcMinK_eq_filter_ge2 hsc hc1 ht2
      have hm2 : maxSum Lc 2 = maxSum (Lc.filter (2 ≤ ·)) 2 := by
        conv_lhs => rw [← hkc_eq2]
        rw [heqC.2, ← heqC.1, hkc_eq2]
      have hms2 := maxSum_ge_two_mul (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2) hLc2_ge2
      clear * - hcm hm2 hms2 htc_def htcp_eq hV3' hV23; omega
    · have hW3' : W₁ = 3 := by clear * - hV4 hWV7'; omega
      have h3c : ∃ y ∈ Lc, 3 ≤ y := by
        by_contra hno3c'; push Not at hno3c'
        have := h1_no3_both_ge9 (by clear * - hp6; omega) hd_eq hW21 hV21 hsb hsc hb1 hc1
          hno3b (fun y hy => by have := hno3c' y hy; clear * - this; omega) (by clear * - hcard; omega) hbsum hcsum h3sum
        clear * - this hWV7'; omega
      rcases h3c with ⟨y, hy, hy3⟩
      have hkc1 : gcMinK Lc V₁ tcp ≤ 1 := by
        have hms1 := maxSum_one_ge_of_mem hsc hy
        by_contra hgt
        have := (gcMinK_spec htcp_hi).2.2 1 (by clear * - hgt; omega)
        clear * - this hms1 hy3 htcp_eq hV4 hV23; omega
      have hLb2_ge2 : 2 ≤ (Lb.filter (2 ≤ ·)).length := by
        have h2b := list_sum_le_two_len_of_no3 hsb hb1 hno3b
        have hcl : 1 ≤ Lc.length := le_trans hc_ge2 (List.length_filter_le _ _)
        clear * - h2b hbsum hd_eq hcard hr_tot hW3' hW21 hcl; omega
      have hkb2 : gcMinK Lb W₁ tbp ≤ 2 := by
        rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, _, _, hLb2_s⟩
        have ht2 : tbp ≤ (Lb.filter (2 ≤ ·)).sum + (W₁ - 1) := by clear * - htbp_eq hW3' hW23 hLb2_s hLb2_ge2; omega
        apply gcMinK_le_of_c3 hsb hb1 ht2 hLb2_ge2; clear * - htbp_eq hW3' hW23; omega
      have hhi : p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
        change p - 3 ≤ (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp)
        clear * - hkb2 hkc1 h1_sp h2_sp hcard hr_tot hqp; omega
      refine ⟨hhi, fun heq => Or.inr (Or.inl ?_)⟩
      change (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp) = p - 3 at heq
      have hkc_eq1 : gcMinK Lc V₁ tcp = 1 := by clear * - heq hkb2 hkc1 h1_sp h2_sp hcard hr_tot hqp; omega
      have hmax : gcMaxK Lc V₁ d_hi = Lc.length - 1 := by change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc_eq1]
      rw [hmax]
      have hcm := minSum_add_maxSum_compl Lc (k := Lc.length - 1) (Nat.sub_le _ _)
      have hlen1 : 1 ≤ Lc.length := le_trans hc_ge2 (List.length_filter_le _ _)
      rw [show Lc.length - (Lc.length - 1) = 1 by clear * - hlen1; omega] at hcm
      have hms1 := maxSum_one_ge_of_mem hsc hy
      clear * - hcm hms1 hy3 htc_def htcp_eq hV4 hV23; omega
  · have hq56 : q = 5 ∨ q = 6 := by clear * - hq567 hq7; omega
    have hkb_ub : gcMinK Lb W₁ tbp ≤ (if tbp ≤ W₁ - 1 then 0 else if tbp ≤ W₁ + 1 then 1 else 2) := by
      split_ifs with h0 h1
      · rw [gcMinK_eq_zero_of_le h0]
      · rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, _, _, hLb2_s⟩
        have ht2 : tbp ≤ (Lb.filter (2 ≤ ·)).sum + (W₁ - 1) := by clear * - h1 hLb2_s hb_ge2 hW3; omega
        apply gcMinK_le_of_c3 hsb hb1 ht2 hb_ge2; clear * - h1 hW3; omega
      · rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, _, _, hLb2_s⟩
        by_cases h2len : 2 ≤ (Lb.filter (2 ≤ ·)).length
        · have ht2 : tbp ≤ (Lb.filter (2 ≤ ·)).sum + (W₁ - 1) := by clear * - htbp_eq hq56 hW23 hLb2_s h2len hW3; omega
          apply gcMinK_le_of_c3 hsb hb1 ht2 h2len; clear * - htbp_eq hq56 hW23 hW3; omega
        · have hle1 : (Lb.filter (2 ≤ ·)).length = 1 := by clear * - hb_ge2 h2len; omega
          have hLb2_le : (Lb.filter (2 ≤ ·)).sum ≤ W₁ := by
            rcases List.length_eq_one_iff.mp hle1 with ⟨a, ha⟩
            have ha' : a ∈ Lb.filter (fun x => decide (2 ≤ x)) := by rw [ha]; exact List.mem_cons_self
            have hleW := hble a (List.mem_filter.mp ha').1
            rw [ha]; simp; exact hleW
          have hgt2 := gcMinK_le_of_gt_ge2 hsb hb1 (by clear * - hLb2_le hW3 htbp_eq hq56 hW23 h0 h1; omega) htbp_hi
          clear * - hgt2 hle1 hLb2_s hW3 htbp_eq hq56 hW23 h0 h1; omega
    have hkc_ub : gcMinK Lc V₁ tcp ≤ (if tcp ≤ V₁ - 1 then 0 else 1) := by
      split_ifs with h0
      · rw [gcMinK_eq_zero_of_le h0]
      · rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, _, _, hLc2_s⟩
        have ht2 : tcp ≤ (Lc.filter (2 ≤ ·)).sum + (V₁ - 1) := by clear * - htcp_eq hq56 hV23 hLc2_s hc_ge2 hV3; omega
        apply gcMinK_le_of_c3 hsc hc1 ht2 hc_ge2; clear * - htcp_eq hq56 hV23 hV3; omega
    have hsum_ub : gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp ≤ q - 4 := by
      clear * - hkb_ub hkc_ub htbp_eq htcp_eq hq56 hW3 hV3 hWV7' hW23 hV23 hr_tot
      split_ifs at hkb_ub hkc_ub <;> omega
    have hhi_cond : p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
      change p - 3 ≤ (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp)
      clear * - hsum_ub hcard hr_tot h1_sp h2_sp hp6 hq56; omega
    refine ⟨hhi_cond, fun heq => ?_⟩
    change (Lb.length - gcMinK Lb W₁ tbp) + (Lc.length - gcMinK Lc V₁ tcp) = p - 3 at heq
    have hsum_eq : gcMinK Lb W₁ tbp + gcMinK Lc V₁ tcp = q - 4 := by
      clear * - heq hcard hr_tot h1_sp h2_sp hp6 hq56; omega
    have hmsB1_2 : 2 ≤ maxSum Lb 1 := by
      rcases List.length_pos_iff_exists_mem.mp (by clear * - hb_ge2; omega : 0 < (Lb.filter (2 ≤ ·)).length) with ⟨z, hz⟩
      exact le_trans (of_decide_eq_true (List.mem_filter.mp hz).2) (maxSum_one_ge_of_mem hsb (List.mem_filter.mp hz).1)
    have hmsC1_2 : 2 ≤ maxSum Lc 1 := by
      rcases List.length_pos_iff_exists_mem.mp (by clear * - hc_ge2; omega : 0 < (Lc.filter (2 ≤ ·)).length) with ⟨z, hz⟩
      exact le_trans (of_decide_eq_true (List.mem_filter.mp hz).2) (maxSum_one_ge_of_mem hsc (List.mem_filter.mp hz).1)
    by_cases hkb0 : gcMinK Lb W₁ tbp = 0
    · right; left
      have hkc1 : gcMinK Lc V₁ tcp = 1 := by
        clear * - hkb0 hsum_eq hkc_ub hq56; split_ifs at hkc_ub <;> omega
      have hq5 : q = 5 := by clear * - hkb0 hkc1 hsum_eq hq56; omega
      have hmax : gcMaxK Lc V₁ d_hi = Lc.length - 1 := by change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc1]
      rw [hmax]
      have hcm := minSum_add_maxSum_compl Lc (k := Lc.length - 1) (Nat.sub_le _ _)
      have hlen1 : 1 ≤ Lc.length := le_trans hc_ge2 (List.length_filter_le _ _)
      rw [show Lc.length - (Lc.length - 1) = 1 by clear * - hlen1; omega] at hcm
      clear * - hcm hmsC1_2 htc_def htcp_eq hq5 hV23 hV3; omega
    · by_cases hkc0 : gcMinK Lc V₁ tcp = 0
      · by_cases htcp_le : tcp ≤ V₁ - 2
        · right; left
          have hmax : gcMaxK Lc V₁ d_hi = Lc.length := by change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc0, Nat.sub_zero]
          rw [hmax, minSum_length]; clear * - htcp_le htc_def hV3; omega
        · left
          have htcp_hi' : tcp ≤ V₁ - 1 := by
            have := (gcMinK_spec htcp_hi).2.1; rw [hkc0, maxSum_zero, zero_add] at this; exact this
          have htcp_eqV : tcp = V₁ - 1 := by clear * - htcp_le htcp_hi'; omega
          by_cases hkb1 : gcMinK Lb W₁ tbp = 1
          · have hq5 : q = 5 := by clear * - hkb1 hkc0 hsum_eq hq56; omega
            have hmax : gcMaxK Lb W₁ d_hi = Lb.length - 1 := by change Lb.length - gcMinK Lb W₁ tbp = _; rw [hkb1]
            rw [hmax]
            have hcm := minSum_add_maxSum_compl Lb (k := Lb.length - 1) (Nat.sub_le _ _)
            have hlen1 : 1 ≤ Lb.length := le_trans hb_ge2 (List.length_filter_le _ _)
            rw [show Lb.length - (Lb.length - 1) = 1 by clear * - hlen1; omega] at hcm
            clear * - hcm hmsB1_2 htb_def htbp_eq htcp_eq htcp_eqV hq5 hW3 hV3 hWV7' hW23 hV23 hr_tot; omega
          · have hkb2 : gcMinK Lb W₁ tbp = 2 := by clear * - hkb0 hkb1 hkc0 hsum_eq hq56; omega
            have hrC1 : rC = 1 := by
              clear * - hkb2 hkb_ub htbp_eq hq56 hW3 hW23 hr_tot
              split_ifs at hkb_ub <;> omega
            have hB0 := (hrC_info hrC1).1
            have hb2_all : ∀ x ∈ Lb, 2 ≤ x := fun x hx => by
              have ho0 : Lb.length - (Lb.filter (2 ≤ ·)).length = 0 := by clear * - h1_counts hB0; omega
              rcases sorted_eq_replicate_one_append_ge2 hsb hb1 with ⟨o, hsp⟩
              have hl : Lb.length = o + (Lb.filter (2 ≤ ·)).length := by
                conv_lhs => rw [hsp]; rw [List.length_append, List.length_replicate]
              have ho0' : o = 0 := by clear * - ho0 hl; omega
              subst ho0'
              rw [hsp] at hx; simp only [List.replicate_zero, List.nil_append, List.mem_filter, decide_eq_true_eq] at hx
              exact hx.2
            have hlen2 : 2 ≤ Lb.length := by clear * - hkb2 h1_sp; omega
            have hms2 : 4 ≤ maxSum Lb 2 := maxSum_ge_two_mul hb2_all hlen2
            have hmax : gcMaxK Lb W₁ d_hi = Lb.length - 2 := by change Lb.length - gcMinK Lb W₁ tbp = _; rw [hkb2]
            rw [hmax]
            have hcm := minSum_add_maxSum_compl Lb (k := Lb.length - 2) (Nat.sub_le _ _)
            rw [show Lb.length - (Lb.length - 2) = 2 by clear * - hlen2; omega] at hcm
            clear * - hcm hms2 htb_def htbp_eq hq56 hW3 hW23; omega
      · have hq6 : q = 6 := by clear * - hkb0 hkc0 hsum_eq hq56; omega
        have hkb1 : gcMinK Lb W₁ tbp = 1 := by clear * - hkb0 hkc0 hsum_eq hq6; omega
        have hkc1 : gcMinK Lc V₁ tcp = 1 := by clear * - hkb0 hkc0 hsum_eq hq6; omega
        have htbp_ub : tbp ≤ W₁ + 1 := by
          by_contra hgt
          have htcp_le : tcp ≤ V₁ - 1 := by clear * - hgt htbp_eq htcp_eq hq6 hW3 hV3 hWV7' hW23 hV23 hr_tot; omega
          have := gcMinK_eq_zero_of_le (L := Lc) htcp_le; exact hkc0 this
        by_cases h3b : ∃ x ∈ Lb, 3 ≤ x
        · left
          rcases h3b with ⟨x, hx, hx3⟩
          have hmax : gcMaxK Lb W₁ d_hi = Lb.length - 1 := by change Lb.length - gcMinK Lb W₁ tbp = _; rw [hkb1]
          rw [hmax]
          have hcm := minSum_add_maxSum_compl Lb (k := Lb.length - 1) (Nat.sub_le _ _)
          have hlen1 : 1 ≤ Lb.length := le_trans hb_ge2 (List.length_filter_le _ _)
          rw [show Lb.length - (Lb.length - 1) = 1 by clear * - hlen1; omega] at hcm
          have hms1 := maxSum_one_ge_of_mem hsb hx
          clear * - hcm hms1 hx3 htb_def htbp_ub hW3; omega
        · right; left
          have h3c : ∃ y ∈ Lc, 3 ≤ y := by
            by_contra hno3c; push Not at h3b hno3c
            have := h1_no3_both_ge9 (by clear * - hp6 hq6; omega) hd_eq hW21 hV21 hsb hsc hb1 hc1
              (fun x hx => by have := h3b x hx; clear * - this; omega)
              (fun y hy => by have := hno3c y hy; clear * - this; omega)
              (by clear * - hcard; omega) hbsum hcsum h3sum
            clear * - this hWV7'; omega
          rcases h3c with ⟨y, hy, hy3⟩
          have hmax : gcMaxK Lc V₁ d_hi = Lc.length - 1 := by change Lc.length - gcMinK Lc V₁ tcp = _; rw [hkc1]
          rw [hmax]
          have hcm := minSum_add_maxSum_compl Lc (k := Lc.length - 1) (Nat.sub_le _ _)
          have hlen1 : 1 ≤ Lc.length := le_trans hc_ge2 (List.length_filter_le _ _)
          rw [show Lc.length - (Lc.length - 1) = 1 by clear * - hlen1; omega] at hcm
          have hms1 := maxSum_one_ge_of_mem hsc hy
          clear * - hcm hms1 hy3 htc_def htcp_eq hq6 hV23 hV3; omega

/-- Helper: `corner43` `lo` + `hleft_ok` at `d_hi = p + sA` for `q ∈ {5, 6, 7}`. -/
private lemma h1_2inA_sbc2_corner43_lo
    {d p q sA W₁ W₂ V₁ V₂ rB rC : ℕ} {B : Multiset ℕ} {Lb Lc : List ℕ}
    (hq567 : q = 5 ∨ q = 6 ∨ q = 7) (hqp : q ≤ p) (hp6 : 6 ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7' : W₁ + V₁ = 7)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (_hsA0' : sA = 0 → 1 ≤ (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      1 ≤ (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC)
    (hr_tot : rB + rC = 1) (hrC_info : rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = W₁)) (hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = V₁))
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC)
    (hno3 : (∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2)) :
    gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 ∧
    (gcMinK Lb W₁ p + gcMinK Lc V₁ p = p - 3 →
      p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1) ∨
      (p < p + sA ∧ gcMinK Lb W₁ (p + 1) + gcMinK Lc V₁ (p + 1) ≤ p - 3)) := by
  have hd_hi_b : p + sA ≤ Lb.sum + (W₁ - 1) := by clear * - hbsum hd_eq hq567 hW21 hWV7' hW3 hV3 hr_tot; omega
  have hd_hi_c : p + sA ≤ Lc.sum + (V₁ - 1) := by clear * - hcsum hd_eq hq567 hV21 hWV7' hW3 hV3 hr_tot; omega
  have hLb_s : Lb.length ≤ Lb.sum := by rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  have hLc_s : Lc.length ≤ Lc.sum := by rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨_, hl, hs, h2⟩; clear * - hl hs h2; omega
  exact h1_r2_gc_super_lo_p_small (d := d) (p := p) (q := q) (sA := sA)
    (W₁ := W₁) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂) (c_leaf := 1) (rB := rB) (rC := rC) (d_hi := p + sA)
    (by clear * - hp6; omega) (by clear * - hq567; omega) (by clear * - hq567; omega) hd_eq
    hW3 hV3 (le_of_eq hWV7'.symm) hW23 hW21 hV23 hV21 le_rfl (by decide) (by clear * - hr_tot; omega)
    (fun _ _ _ => hr_tot) (fun _ h => by clear * - h; omega)
    hsb hsc hb1 hc1 hble hcle hb_ge2 hc_ge2 (by clear * - hcard; omega) hbsum hcsum
    (le_trans (Nat.le_add_right _ _) hd_hi_b) (le_trans (Nat.le_add_right _ _) hd_hi_c)
    (fun _ => by
      have hMB_ge : Lc.length ≤ (Lb.sum - Lb.length) + W₁ - 4 := by
        clear * - hbsum hd_eq hcard hW21 hWV7' hW3 hV3 hr_tot hq567 hLb_s; omega
      have hkc_le : gcMinK Lc V₁ p ≤ Lc.length := (gcMinK_spec (le_trans (Nat.le_add_right _ _) hd_hi_c)).1
      refine ⟨by clear * - hkc_le hMB_ge; omega, fun heq => ?_⟩
      rw [show gcMinK Lc V₁ p = Lc.length by clear * - heq hkc_le hMB_ge; omega, maxSum_length]
      by_cases hrC1 : rC = 1
      · have ⟨_, hsA1⟩ := hrC_info hrC1
        clear * - hcsum hd_eq hq567 hV21 hWV7' hW3 hV3 hr_tot hrC1 hsA1; omega
      · clear * - hcsum hd_eq hq567 hV21 hWV7' hW3 hV3 hr_tot hrC1; omega)
    (fun _ => by
      have hMC_ge : Lb.length ≤ (Lc.sum - Lc.length) + V₁ - 4 := by
        by_cases hrC1 : rC = 1
        · have ⟨_, hsA1⟩ := hrC_info hrC1; clear * - hcsum hd_eq hcard hV21 hWV7' hW3 hV3 hr_tot hrC1 hsA1 hq567 hLc_s; omega
        · clear * - hcsum hd_eq hcard hV21 hWV7' hW3 hV3 hr_tot hrC1 hq567 hLc_s; omega
      have hkb_le : gcMinK Lb W₁ p ≤ Lb.length := (gcMinK_spec (le_trans (Nat.le_add_right _ _) hd_hi_b)).1
      refine ⟨by clear * - hkb_le hMC_ge; omega, fun heq => ?_⟩
      rw [show gcMinK Lb W₁ p = Lb.length by clear * - heq hkb_le hMC_ge; omega, maxSum_length]
      clear * - hbsum hd_eq hq567 hW21 hWV7' hW3 hV3 hr_tot; omega)
    (fun hp5' => by clear * - hp5' hp6; omega) (by simpa using h3sum)
    (fun hp6' _ => by
      rcases hno3 with hno3b | hno3c
      · have hb2' := list_sum_le_two_len_of_no3 hsb hb1 hno3b
        by_cases hV4 : V₁ = 4
        · right; right; refine ⟨?_, hV4⟩
          by_contra hno4; push Not at hno4
          have hLc3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsc hc1 (fun y hy => by have := hno4 y hy; clear * - this; omega)
          clear * - hb2' hLc3 hbsum hcsum hcard hd_eq hp6' hq567 hqp h3sum hWV7' hV4 hW21 hV21 hr_tot; omega
        · exfalso
          have hV3' : V₁ = 3 := by clear * - hV4 hW3 hV3 hWV7'; omega
          have hW4 : W₁ = 4 := by clear * - hV3' hWV7'; omega
          have hLc3 := list_sum_le_three_sub_one_of_not_c1 hsc hc1 (fun y hy => by have := hcle y hy; clear * - this hV3'; omega)
            (fun hall => hnot_c1Lc (fun y hy => by rw [hV3']; exact hall y hy))
          clear * - hb2' hLc3 hbsum hcsum hcard hd_eq hp6' hq567 hqp h3sum hW4 hV3' hW21 hV21 hr_tot; omega
      · have hc2' := list_sum_le_two_len_of_no3 hsc hc1 hno3c
        by_cases hW4 : W₁ = 4
        · right; left; refine ⟨?_, hW4⟩
          by_contra hno4; push Not at hno4
          have hLb3 := list_sum_le_mul_sub_ones (U := 3) (by decide) hsb hb1 (fun x hx => by have := hno4 x hx; clear * - this; omega)
          clear * - hc2' hLb3 hbsum hcsum hcard hd_eq hp6' hq567 hqp h3sum hWV7' hW4 hW21 hV21 hr_tot; omega
        · exfalso
          have hW3' : W₁ = 3 := by clear * - hW4 hW3 hV3 hWV7'; omega
          have hV4 : V₁ = 4 := by clear * - hW3' hWV7'; omega
          have hLb3 := list_sum_le_three_sub_one_of_not_c1 hsb hb1 (fun x hx => by have := hble x hx; clear * - this hW3'; omega)
            (fun hall => hnot_c1Lb (fun x hx => by rw [hW3']; exact hall x hx))
          clear * - hc2' hLb3 hbsum hcsum hcard hd_eq hp6' hq567 hqp h3sum hW3' hV4 hW21 hV21 hr_tot; omega)

/-- Helper: `h1_2inA_generic_sbc2` Corner 2 (`q ∈ {5, 6, 7} ∧ W₁ + V₁ = 7 ∧ (no3b ∨ no3c)`). -/
private lemma h1_2inA_sbc2_corner43
    {d p q sA W₁ W₂ V₁ V₂ rB rC : ℕ} {B C : Multiset ℕ} {Lb Lc : List ℕ}
    (hq567 : q = 5 ∨ q = 6 ∨ q = 7) (hqp : q ≤ p) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7' : W₁ + V₁ = 7)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (hr_tot : rB + rC = 1) (hrC_info : rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hB_L : B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1))
    (hC_L : C = V₁ ::ₘ V₂ ::ₘ (1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = W₁)) (hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = V₁))
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length) (hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (h1_counts : B.count 1 = (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      C.count 1 = (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC)
    (h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC)
    (hno3 : (∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2))
    (hq7_ok : q = 7 → (W₁ = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨ (V₁ = 4 ∧ ∀ x ∈ Lb, x ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsA0' : sA = 0 → 1 ≤ (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      1 ≤ (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC := fun h => by
    have := hsA0 h; clear * - this h1_counts; omega
  have hp6 : 6 ≤ p := by
    by_contra hlt
    have hp5' : p = 5 := by clear * - hlt hqp hq567; omega
    have hq5' : q = 5 := by clear * - hlt hqp hq567; omega
    rcases hno3 with hno3b | hno3c
    · have hb2' := list_sum_le_two_len_of_no3 hsb hb1 hno3b
      have hCu := list_sum_le_mul_sub_ones (by clear * - hV3; omega) hsc hc1 hcle
      by_cases hW4 : W₁ = 4
      · have hV3' : V₁ = 3 := by clear * - hW4 hWV7'; omega
        rw [hV3'] at hCu; clear * - hb2' hCu hbsum hcsum hcard hd_eq hp5' hq5' h3sum hsA0' h1_counts hsBC hW4 hV3' hW21 hV21 hr_tot; omega
      · have hW3' : W₁ = 3 := by clear * - hW4 hW3 hV3 hWV7'; omega
        have hV4 : V₁ = 4 := by clear * - hW3' hWV7'; omega
        rw [hV4] at hCu; clear * - hb2' hCu hbsum hcsum hcard hd_eq hp5' hq5' h3sum hsA0' h1_counts hsBC hW3' hV4 hW21 hV21 hr_tot; omega
    · have hc2' := list_sum_le_two_len_of_no3 hsc hc1 hno3c
      have hBu := list_sum_le_mul_sub_ones (by clear * - hW3; omega) hsb hb1 hble
      by_cases hW4 : W₁ = 4
      · have hV3' : V₁ = 3 := by clear * - hW4 hWV7'; omega
        rw [hW4] at hBu; clear * - hc2' hBu hbsum hcsum hcard hd_eq hp5' hq5' h3sum hsA0' h1_counts hsBC hW4 hV3' hW21 hV21 hr_tot; omega
      · have hW3' : W₁ = 3 := by clear * - hW4 hW3 hV3 hWV7'; omega
        have hV4 : V₁ = 4 := by clear * - hW3' hWV7'; omega
        rw [hW3'] at hBu; clear * - hc2' hBu hbsum hcsum hcard hd_eq hp5' hq5' h3sum hsA0' h1_counts hsBC hW3' hV4 hW21 hV21 hr_tot; omega
  have hd_hi_b : p + sA ≤ Lb.sum + (W₁ - 1) := by clear * - hbsum hd_eq hq567 hW21 hWV7' hW3 hV3 hr_tot; omega
  have hd_hi_c : p + sA ≤ Lc.sum + (V₁ - 1) := by clear * - hcsum hd_eq hq567 hV21 hWV7' hW3 hV3 hr_tot; omega
  have hlo_p := h1_2inA_sbc2_corner43_lo hq567 hqp hp6 hd_eq hW3 hV3 hWV7' hW23 hW21 hV23 hV21
    hsA0' hr_tot hrC_info hsb hsc hb1 hc1 hble hcle hnot_c1Lb hnot_c1Lc hb_ge2 hc_ge2 hcard hbsum hcsum h3sum hno3
  have hhi_pair := h1_2inA_sbc2_corner43_hi hq567 hqp hp6 hd_eq hW3 hV3 hWV7' hW23 hW21 hV23 hV21
    hr_tot hrC_info hsb hsc hb1 hc1 hble hcle hb_ge2 hc_ge2 hcard hbsum hcsum ⟨h1_counts.1, trivial⟩ h3sum hq7_ok
  have hres := h1_r2_gc_master_r1 (w₂ := 2) (v₂ := 1) (c_leaf := 1) (s₂ := 0)
    (by clear * - hp6; omega) (by clear * - hq567; omega) (Nat.zero_le sA) hd_eq rfl rfl
    (by decide) (by clear * - hW23; omega) le_rfl (by clear * - hV23; omega) le_rfl (by decide)
    (by clear * - hW23 hV23; omega) hW3 hV3 (le_of_eq hWV7'.symm) hsb hsc hb1 hc1 hble hcle hgb hgc
    hnot_all_b hnot_all_c hsp2 (by clear * - hcard; omega) hbsum hcsum (Or.inl (by clear * - hr_tot; omega))
    (Nat.le_add_right _ _) le_rfl hd_hi_b hd_hi_c hlo_p.1 hhi_pair.1 hlo_p.2 hhi_pair.2
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, ← hB_L], by rw [hfz, ← hC_L], hxyz, htr⟩

/-- Helper: `h1_2inA_generic_sbc2` oriented core (`1 ∈ C`, `2 ≤ sB + sC`, `¬ const+1`, `¬ both-spread-1`). -/
private lemma h1_2inA_generic_sbc2_oriented {d p q sA : ℕ} {B C : Multiset ℕ}
    (hd12 : 12 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p)
    (hd_eq : p + q + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBr2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hCr2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hCr3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hC1 : 1 ∈ C) (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (h3_1s : 3 ≤ 2 * sA + B.count 1 + C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1B : ¬ (∃ W : ℕ, ∀ x ∈ B, x = 1 ∨ x = W))
    (hnot_c1C : ¬ (∃ V : ℕ, ∀ y ∈ C, y = 1 ∨ y = V))
    (hnot_sp1 : ∀ W₁ V₁ : ℕ, (∀ x ∈ B, x ≤ W₁) → W₁ ∈ B → (∀ y ∈ C, y ≤ V₁) → V₁ ∈ C →
      7 ≤ W₁ + V₁ ∧ ((∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases extract_top2_ge3_rem hB hBr2 hBr3 with ⟨W₁, W₂, B_rem, hB_eq, hW23, hW21, hB_le, _, hB_ge2_rem⟩
  rcases extract_top2_ge3_rem hC hCr2 hCr3 with ⟨V₁, V₂, C_rem, hC_eq, hV23, hV21, hC_le, _, hC_ge2_rem⟩
  have hW3 : 3 ≤ W₁ := le_trans hW23 hW21
  have hV3 : 3 ≤ V₁ := le_trans hV23 hV21
  have hB_le_all : ∀ x ∈ B, x ≤ W₁ := fun x hx => by
    rw [hB_eq] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hW21
      · exact le_trans (hB_le x hx) hW21
  have hC_le_all : ∀ y ∈ C, y ≤ V₁ := fun y hy => by
    rw [hC_eq] at hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact hV21
      · exact le_trans (hC_le y hy) hV21
  have hW1_mem : W₁ ∈ B := by rw [hB_eq]; exact Multiset.mem_cons_self _ _
  have hV1_mem : V₁ ∈ C := by rw [hC_eq]; exact Multiset.mem_cons_self _ _
  obtain ⟨hWV7, hsp2_raw⟩ := hnot_sp1 W₁ V₁ hB_le_all hW1_mem hC_le_all hV1_mem
  have h1_Crem : 1 ∈ C_rem := by
    rw [hC_eq] at hC1
    rcases Multiset.mem_cons.mp hC1 with h | h
    · omega
    · rcases Multiset.mem_cons.mp h with h | h
      · omega
      · exact h
  set C_rem1 := C_rem.erase 1
  have hC_rem_eq : 1 ::ₘ C_rem1 = C_rem := Multiset.cons_erase h1_Crem
  have hsplit : ∃ (rB rC : ℕ) (Lb Lc : List ℕ),
      rB + rC = 1 ∧ (rC = 1 → B.count 1 = 0 ∧ 1 ≤ sA) ∧
      Lb.Pairwise (· ≤ ·) ∧ Lc.Pairwise (· ≤ ·) ∧
      B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      C = V₁ ::ₘ V₂ ::ₘ (1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) := by
    by_cases h1B : 1 ∈ B_rem
    · rcases exists_sorted_list (B_rem.erase 1) with ⟨Lb, hLb_eq, hsb⟩
      rcases exists_sorted_list C_rem1 with ⟨Lc, hLc_eq, hsc⟩
      refine ⟨1, 0, Lb, Lc, rfl, fun h => by omega, hsb, hsc, ?_, ?_⟩
      · rw [hB_eq, hLb_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.cons_erase h1B]
      · rw [hC_eq, ← hC_rem_eq, hLc_eq, Multiset.replicate_zero, add_zero]
    · have hB0 : B.count 1 = 0 := by
        rw [hB_eq, Multiset.count_cons_of_ne (by omega), Multiset.count_cons_of_ne (by omega)]
        exact Multiset.count_eq_zero.mpr h1B
      have hsA1 : 1 ≤ sA := by by_contra h0; have := (hsA0 (by omega)).1; omega
      have h1C2 : 1 ∈ C_rem1 := by
        have : C.count 1 = C_rem1.count 1 + 1 := by
          rw [hC_eq, ← hC_rem_eq, Multiset.count_cons_of_ne (by omega), Multiset.count_cons_of_ne (by omega),
            Multiset.count_cons_self]
        exact Multiset.count_pos.mp (by omega)
      rcases exists_sorted_list B_rem with ⟨Lb, hLb_eq, hsb⟩
      rcases exists_sorted_list (C_rem1.erase 1) with ⟨Lc, hLc_eq, hsc⟩
      refine ⟨0, 1, Lb, Lc, rfl, fun _ => ⟨hB0, hsA1⟩, hsb, hsc, ?_, ?_⟩
      · rw [hB_eq, hLb_eq, Multiset.replicate_zero, add_zero]
      · rw [hC_eq, ← hC_rem_eq, hLc_eq, Multiset.replicate_one, add_comm, Multiset.singleton_add,
          Multiset.cons_erase h1C2]
  rcases hsplit with ⟨rB, rC, Lb, Lc, hr_tot, hrC_info, hsb, hsc, hB_L, hC_L⟩
  have hb1 : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hB.1 x (by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy =>
    hC.1 y (by rw [hC_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have hble : ∀ x ∈ Lb, x ≤ W₁ := fun x hx =>
    hB_le_all x (by rw [hB_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
  have hcle : ∀ y ∈ Lc, y ≤ V₁ := fun y hy =>
    hC_le_all y (by rw [hC_L]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy))))))
  have hnot_c1Lb : ¬ (∀ x ∈ Lb, x = 1 ∨ x = W₁) := fun hall => hnot_c1B ⟨W₁, fun x hx => by
    by_cases hW2eq : W₂ = W₁
    · rw [hB_L] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact Or.inr rfl
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact Or.inr hW2eq
        · rcases Multiset.mem_add.mp hx with hx | hx
          · exact hall x (Multiset.mem_coe.mp hx)
          · exact Or.inl (Multiset.eq_of_mem_replicate hx)
    · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B_rem.filter (2 ≤ ·)).card by clear * - hB_ge2_rem; omega)) with ⟨z, hz⟩
      have hz_m := (Multiset.mem_filter.mp hz).1
      have hz2 := (Multiset.mem_filter.mp hz).2
      have hz_lt : z < W₁ := lt_of_le_of_lt (hB_le z hz_m) (by clear * - hW21 hW2eq; omega)
      have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
        multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
      rw [hEq] at hz_m
      rcases Multiset.mem_add.mp hz_m with h | h
      · rcases hall z (Multiset.mem_coe.mp h) with h1 | hW
        · clear * - h1 hz2; omega
        · clear * - hW hz_lt; omega
      · have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega⟩
  have hnot_c1Lc : ¬ (∀ y ∈ Lc, y = 1 ∨ y = V₁) := fun hall => hnot_c1C ⟨V₁, fun y hy => by
    by_cases hV2eq : V₂ = V₁
    · rw [hC_L] at hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact Or.inr rfl
      · rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact Or.inr hV2eq
        · rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact Or.inl rfl
          · rcases Multiset.mem_add.mp hy with hy | hy
            · exact hall y (Multiset.mem_coe.mp hy)
            · exact Or.inl (Multiset.eq_of_mem_replicate hy)
    · rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (C_rem.filter (2 ≤ ·)).card by clear * - hC_ge2_rem; omega)) with ⟨z, hz⟩
      have hz_m := (Multiset.mem_filter.mp hz).1
      have hz2 := (Multiset.mem_filter.mp hz).2
      have hz_lt : z < V₁ := lt_of_le_of_lt (hC_le z hz_m) (by clear * - hV21 hV2eq; omega)
      have hEq : C_rem = 1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) :=
        multiset_cons_inj (multiset_cons_inj (hC_eq.symm.trans hC_L))
      rw [hEq] at hz_m
      rcases Multiset.mem_cons.mp hz_m with rfl | hz_m
      · clear * - hz2; omega
      · rcases Multiset.mem_add.mp hz_m with h | h
        · rcases hall z (Multiset.mem_coe.mp h) with h1 | hV
          · clear * - h1 hz2; omega
          · clear * - hV hz_lt; omega
        · have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega⟩
  have hgb : maxGapOk (W₁ - 2) Lb := maxGapOk_of_not_const1 hW3 hsb hb1 hble hnot_c1Lb
  have hgc : maxGapOk (V₁ - 2) Lc := maxGapOk_of_not_const1 hV3 hsc hc1 hcle hnot_c1Lc
  have hnot_all_b : ∃ x ∈ Lb, x < W₁ := by
    by_contra hno; push Not at hno
    exact hnot_c1Lb (fun x hx => Or.inr (le_antisymm (hble x hx) (hno x hx)))
  have hnot_all_c : ∃ y ∈ Lc, y < V₁ := by
    by_contra hno; push Not at hno
    exact hnot_c1Lc (fun y hy => Or.inr (le_antisymm (hcle y hy) (hno y hy)))
  have hLb_cs : B.card = Lb.length + 2 + rB ∧ B.sum = Lb.sum + W₁ + W₂ + rB := by
    rw [hB_L]; simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate,
      Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact ⟨by clear * -; omega, by clear * -; omega⟩
  have hLc_cs : C.card = Lc.length + 3 + rC ∧ C.sum = Lc.sum + V₁ + V₂ + 1 + rC := by
    rw [hC_L]; simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate,
      Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact ⟨by clear * -; omega, by clear * -; omega⟩
  have hbsum : Lb.sum + W₁ + W₂ + rB = d := by rw [← hLb_cs.2, hB.2.1]
  have hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d := by rw [← hLc_cs.2, hC.2.1]
  have hcard : Lb.length + Lc.length + rB + rC = q + p - 6 := by
    clear * - hcard_tot hd_eq hLb_cs hLc_cs hq4 hp5; omega
  have hb_ge2 : 1 ≤ (Lb.filter (2 ≤ ·)).length := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (B_rem.filter (2 ≤ ·)).card by clear * - hB_ge2_rem; omega)) with ⟨z, hz⟩
    have hz_m := (Multiset.mem_filter.mp hz).1
    have hz2 := (Multiset.mem_filter.mp hz).2
    have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
      multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
    rw [hEq] at hz_m
    rcases Multiset.mem_add.mp hz_m with h | h
    · exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr ⟨Multiset.mem_coe.mp h, decide_eq_true hz2⟩⟩
    · exfalso; have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega
  have hc_ge2 : 1 ≤ (Lc.filter (2 ≤ ·)).length := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (show 0 < (C_rem.filter (2 ≤ ·)).card by clear * - hC_ge2_rem; omega)) with ⟨z, hz⟩
    have hz_m := (Multiset.mem_filter.mp hz).1
    have hz2 := (Multiset.mem_filter.mp hz).2
    have hEq : C_rem = 1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) :=
      multiset_cons_inj (multiset_cons_inj (hC_eq.symm.trans hC_L))
    rw [hEq] at hz_m
    rcases Multiset.mem_cons.mp hz_m with rfl | hz_m
    · clear * - hz2; omega
    · rcases Multiset.mem_add.mp hz_m with h | h
      · exact List.length_pos_iff_exists_mem.mpr ⟨z, List.mem_filter.mpr ⟨Multiset.mem_coe.mp h, decide_eq_true hz2⟩⟩
      · exfalso; have := Multiset.eq_of_mem_replicate h; clear * - this hz2; omega
  have h1_counts : B.count 1 = (Lb.length - (Lb.filter (2 ≤ ·)).length) + rB ∧
      C.count 1 = (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rC := by
    refine ⟨?_, ?_⟩
    · rw [hB_L, Multiset.count_cons_of_ne (by clear * - hW3; omega), Multiset.count_cons_of_ne (by clear * - hW23; omega),
        Multiset.count_add, Multiset.count_replicate_self, sorted_list_count_one hsb hb1]
    · rw [hC_L, Multiset.count_cons_of_ne (by clear * - hV3; omega), Multiset.count_cons_of_ne (by clear * - hV23; omega),
        Multiset.count_cons_self, Multiset.count_add, Multiset.count_replicate_self, sorted_list_count_one hsc hc1]
      clear * -; omega
  have hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁) := by
    rcases hsp2_raw with ⟨x, hx, hx2, hxw⟩ | ⟨y, hy, hy2, hyv⟩
    · by_cases hW2_eq : x = W₂ ∧ x ∉ Lb
      · rcases List.length_pos_iff_exists_mem.mp (by
          have := list_sum_sub_len_filter_ge2 hsb hb1; rcases this with ⟨_, hl, _⟩; clear * - hl hb_ge2; omega : 0 < Lb.length) with ⟨z, hz⟩
        have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
          multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
        have hzB : z ∈ B_rem := by rw [hEq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hz))
        exact Or.inl ⟨z, hz, by have := hB_le z hzB; clear * - this hW2_eq hxw; omega⟩
      · left; refine ⟨x, ?_, hxw⟩
        rw [hB_L] at hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · clear * - hxw; omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · by_contra hno; exact hW2_eq ⟨rfl, hno⟩
          · rcases Multiset.mem_add.mp hx with hx | hx
            · exact Multiset.mem_coe.mp hx
            · exfalso; have := Multiset.eq_of_mem_replicate hx; clear * - this hx2; omega
    · by_cases hV2_eq : y = V₂ ∧ y ∉ Lc
      · rcases List.length_pos_iff_exists_mem.mp (by
          have := list_sum_sub_len_filter_ge2 hsc hc1; rcases this with ⟨_, hl, _⟩; clear * - hl hc_ge2; omega : 0 < Lc.length) with ⟨z, hz⟩
        have hEq : C_rem = 1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) :=
          multiset_cons_inj (multiset_cons_inj (hC_eq.symm.trans hC_L))
        have hzC : z ∈ C_rem := by rw [hEq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hz)))
        exact Or.inr ⟨z, hz, by have := hC_le z hzC; clear * - this hV2_eq hyv; omega⟩
      · right; refine ⟨y, ?_, hyv⟩
        rw [hC_L] at hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · clear * - hyv; omega
        · rcases Multiset.mem_cons.mp hy with rfl | hy
          · by_contra hno; exact hV2_eq ⟨rfl, hno⟩
          · rcases Multiset.mem_cons.mp hy with rfl | hy
            · clear * - hy2; omega
            · rcases Multiset.mem_add.mp hy with hy | hy
              · exact Multiset.mem_coe.mp hy
              · exfalso; have := Multiset.eq_of_mem_replicate hy; clear * - this hy2; omega
  have h3sum : 3 ≤ 2 * sA + (Lb.length - (Lb.filter (2 ≤ ·)).length) +
      (Lc.length - (Lc.filter (2 ≤ ·)).length) + 1 + rB + rC := by
    clear * - h3_1s h1_counts; omega
  by_cases hcorner : (q = 4 ∧ W₁ ≤ 4 ∧ V₁ ≤ 4) ∨
      ((q = 5 ∨ q = 6) ∧ W₁ + V₁ = 7 ∧ ((∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2))) ∨
      (q = 7 ∧ W₁ + V₁ = 7 ∧ ((W₁ = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨ (V₁ = 4 ∧ ∀ x ∈ Lb, x ≤ 2))) ∨
      ((q = 4 ∨ q = 5) ∧ W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2) ∨
      ((q = 4 ∨ q = 5) ∧ V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb, x ≤ 2)
  · rcases hcorner with ⟨rfl, hWle4, hVle4⟩ | ⟨hq56, hWV7', hno3⟩ | ⟨rfl, hWV7', hq7_c⟩ | ⟨hq45, hW5, hV3', hno3c⟩ | ⟨hq45, hV5, hW3', hno3b⟩
    · exact h1_2inA_sbc2_corner_q4 hd12 hp5 hd_eq hB hC hBr3 hCr3 hB_eq hC_eq h1_Crem hC_rem_eq
        hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hWle4 hVle4 hB_le hB_le_all hC_le_all hW1_mem hV1_mem
        hB_ge2_rem hC_ge2_rem hsBC hsA0 hcard_tot hnot_c1B hnot_c1C hsp2_raw hr_tot hrC_info
        hsb hsc hB_L hC_L hb1 hc1 hble hcle hnot_c1Lb hnot_c1Lc hgb hgc hnot_all_b hnot_all_c
        hsp2 hb_ge2 hc_ge2 hcard hbsum hcsum h1_counts h3sum
    · exact h1_2inA_sbc2_corner43 (hq56.imp id Or.inl) hqp hd_eq hW3 hV3 hWV7' hW23 hW21 hV23 hV21
        hsBC hsA0 hr_tot hrC_info hsb hsc hB_L hC_L hb1 hc1 hble hcle hnot_c1Lb hnot_c1Lc
        hgb hgc hnot_all_b hnot_all_c hsp2 hb_ge2 hc_ge2 hcard hbsum hcsum h1_counts h3sum hno3
        (fun h => by clear * - h hq56; omega)
    · exact h1_2inA_sbc2_corner43 (Or.inr (Or.inr rfl)) hqp hd_eq hW3 hV3 hWV7' hW23 hW21 hV23 hV21
        hsBC hsA0 hr_tot hrC_info hsb hsc hB_L hC_L hb1 hc1 hble hcle hnot_c1Lb hnot_c1Lc
        hgb hgc hnot_all_b hnot_all_c hsp2 hb_ge2 hc_ge2 hcard hbsum hcsum h1_counts h3sum
        (hq7_c.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) (fun _ => hq7_c)
    · have hB_sp2 : (∃ x ∈ B, 2 ≤ x ∧ x ≤ 3) ∨ 3 ≤ B.count 1 + C.count 1 := by
        rcases hsp2_raw with ⟨x, hx, hx2, hxw⟩ | ⟨y, hy, hy2, hyv⟩
        · exact Or.inl ⟨x, hx, hx2, by clear * - hxw hW5; omega⟩
        · exfalso; clear * - hy2 hyv hV3'; omega
      have hC_332 : ∃ C_rem' : Multiset ℕ, C = 3 ::ₘ 3 ::ₘ C_rem' ∧ ∀ y ∈ C_rem', y ≤ 2 := by
        refine ⟨C_rem, by rw [hC_eq, hV3', show V₂ = 3 by clear * - hV23 hV21 hV3'; omega], fun y hy => ?_⟩
        have hEq : C_rem = 1 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) :=
          multiset_cons_inj (multiset_cons_inj (hC_eq.symm.trans hC_L))
        rw [hEq] at hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · decide
        · rcases Multiset.mem_add.mp hy with hy | hy
          · exact hno3c y (Multiset.mem_coe.mp hy)
          · rw [Multiset.eq_of_mem_replicate hy]; decide
      exact h1_2inA_sbc2_corner53 hq45 hqp hp5 hd_eq hB hC hBr2 hCr2 hBr3 hCr3 hsBC hsA0 h3_1s
        hcard_tot hnot_c1B hB_sp2 ⟨by rw [← hW5]; exact hW1_mem, fun x hx => by have := hB_le_all x hx; clear * - this hW5; omega⟩ hC_332
    · have hC_sp2 : (∃ y ∈ C, 2 ≤ y ∧ y ≤ 3) ∨ 3 ≤ C.count 1 + B.count 1 := by
        rcases hsp2_raw with ⟨x, hx, hx2, hxw⟩ | ⟨y, hy, hy2, hyv⟩
        · exfalso; clear * - hx2 hxw hW3'; omega
        · exact Or.inl ⟨y, hy, hy2, by clear * - hyv hV5; omega⟩
      have hB_332 : ∃ B_rem' : Multiset ℕ, B = 3 ::ₘ 3 ::ₘ B_rem' ∧ ∀ x ∈ B_rem', x ≤ 2 := by
        refine ⟨B_rem, by rw [hB_eq, hW3', show W₂ = 3 by clear * - hW23 hW21 hW3'; omega], fun x hx => ?_⟩
        have hEq : B_rem = (Lb : Multiset ℕ) + Multiset.replicate rB 1 :=
          multiset_cons_inj (multiset_cons_inj (hB_eq.symm.trans hB_L))
        rw [hEq] at hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hno3b x (Multiset.mem_coe.mp hx)
        · rw [Multiset.eq_of_mem_replicate hx]; decide
      exact realizable_swap_bc (h1_2inA_sbc2_corner53 hq45 hqp hp5 hd_eq hC hB hCr2 hBr2 hCr3 hBr3
        (by clear * - hsBC; omega) (fun h => (hsA0 h).symm) (by clear * - h3_1s; omega) (by clear * - hcard_tot; omega) hnot_c1C hC_sp2
        ⟨by rw [← hV5]; exact hV1_mem, fun y hy => by have := hC_le_all y hy; clear * - this hV5; omega⟩ hB_332)
  · have hnot_q4 : ¬ (q = 4 ∧ W₁ ≤ 4 ∧ V₁ ≤ 4) := fun h => hcorner (Or.inl h)
    have hnot_43_q56 : ¬ ((q = 5 ∨ q = 6) ∧ W₁ + V₁ = 7 ∧ ((∀ x ∈ Lb, x ≤ 2) ∨ (∀ y ∈ Lc, y ≤ 2))) :=
      fun h => hcorner (Or.inr (Or.inl h))
    have hnot_43_q7 : ¬ (q = 7 ∧ W₁ + V₁ = 7 ∧ ((W₁ = 4 ∧ ∀ y ∈ Lc, y ≤ 2) ∨ (V₁ = 4 ∧ ∀ x ∈ Lb, x ≤ 2))) :=
      fun h => hcorner (Or.inr (Or.inr (Or.inl h)))
    have hnot_53_q45 : ¬ ((q = 4 ∨ q = 5) ∧ W₁ = 5 ∧ V₁ = 3 ∧ ∀ y ∈ Lc, y ≤ 2) :=
      fun h => hcorner (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hnot_35_q45 : ¬ ((q = 4 ∨ q = 5) ∧ V₁ = 5 ∧ W₁ = 3 ∧ ∀ x ∈ Lb, x ≤ 2) :=
      fun h => hcorner (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hd_eq' : q + p + 2 + sA = d := by clear * - hd_eq; omega
    have hhi := h1_r2_gc_super_hi_q hq4 hqp hp5 hd_eq' hW3 hV3 hWV7 hW23 hW21 hV23 hV21
      hr_tot hsb hsc hb1 hc1 hb_ge2 hc_ge2 hcard hbsum hcsum h3sum
    set d_hi := min (q + sA) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    have hq_b : q ≤ Lb.sum + (W₁ - 1) := le_trans hhi.1 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hq_c : q ≤ Lc.sum + (V₁ - 1) := le_trans hhi.1 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hlo := h1_r2_gc_super_lo_q (d_hi := d_hi) hq4 hqp hp5 hd_eq' hW3 hV3 hWV7 hW23 hW21 hV23 hV21
      hr_tot (fun h => (hrC_info h).2) hsb hsc hb1 hc1 hble hcle hb_ge2 hc_ge2 hcard hbsum hcsum
      hq_b hq_c hnot_q4 hnot_43_q56 hnot_43_q7 hnot_53_q45 hnot_35_q45 h3sum
    have hres := h1_r2_gc_master_r1 (w₂ := 2) (v₂ := 1) (c_leaf := 1) (s₂ := 0)
      hq4 (by clear * - hp5; omega) (Nat.zero_le sA) hd_eq' rfl rfl
      (by decide) (by clear * - hW23; omega) le_rfl (by clear * - hV23; omega) le_rfl (by decide)
      (by clear * - hW23 hV23; omega)
      hW3 hV3 hWV7 hsb hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2
      hcard hbsum hcsum (Or.inl (by clear * - hr_tot; omega)) hhi.1 (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
      hlo.1 hhi.2.1 hlo.2 hhi.2.2
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], by rw [hfy, ← hB_L], by rw [hfz, ← hC_L], hxyz, htr⟩

/-- Complete symmetric `sBC ≥ 2` generic theorem (zero `Ortho2`, zero `OrthoBowTie`!). -/
private lemma h1_2inA_generic_sbc2 {d p q sA : ℕ} {B C : Multiset ℕ}
    (hd12 : 12 ≤ d) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p)
    (hd_eq : p + q + 2 + sA = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBr2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hCr2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hCr3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hsBC : 2 ≤ B.count 1 + C.count 1)
    (hsA0 : sA = 0 → 1 ≤ B.count 1 ∧ 1 ≤ C.count 1)
    (h3_1s : 3 ≤ 2 * sA + B.count 1 + C.count 1)
    (hcard_tot : B.card + C.card + 3 + sA = d)
    (hnot_c1B : ¬ (∃ W : ℕ, ∀ x ∈ B, x = 1 ∨ x = W))
    (hnot_c1C : ¬ (∃ V : ℕ, ∀ y ∈ C, y = 1 ∨ y = V))
    (hnot_sp1 : ∀ W₁ V₁ : ℕ, (∀ x ∈ B, x ≤ W₁) → W₁ ∈ B → (∀ y ∈ C, y ≤ V₁) → V₁ ∈ C →
      7 ≤ W₁ + V₁ ∧ ((∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hC1 : 1 ∈ C
  · exact h1_2inA_generic_sbc2_oriented hd12 hq4 hqp hp5 hd_eq hB hC hBr2 hCr2 hBr3 hCr3
      hC1 hsBC hsA0 h3_1s hcard_tot hnot_c1B hnot_c1C hnot_sp1
  · have hC0 : C.count 1 = 0 := Multiset.count_eq_zero.mpr hC1
    have hB1 : 1 ∈ B := Multiset.count_pos.mp (by omega)
    exact realizable_swap_bc (h1_2inA_generic_sbc2_oriented hd12 hq4 hqp hp5 hd_eq hC hB hCr2 hBr2 hCr3 hBr3
      hB1 (by omega) (fun h => (hsA0 h).symm) (by omega) (by omega) hnot_c1C hnot_c1B
      (fun V₁ W₁ hCle hV hBle hW => by
        obtain ⟨h7, hsp⟩ := hnot_sp1 W₁ V₁ hBle hW hCle hV
        exact ⟨by omega, hsp.symm⟩))

/-! ### Section 4A.2: Complete `both-const1 (W = V = 3)` -/

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 hno_bt h2in hcase
  have ha_i := hall a (by simp)
  have hb_i := hall b (by simp)
  have hc_i := hall c (by simp)
  rcases decomp_r2_eq3_2in ha_i.1 hra3 ha_i.2.2 h2in with ⟨p, q, sA, hq3, hqp, ha_eq, hd_eq, ha_c1⟩
  have ha_card : a.card = 3 + sA := by rw [ha_eq]; simp; omega
  have do_q3 : 3 ∈ a → ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
    intro h3in
    have hq3' : q = 3 := by
      rw [ha_eq] at h3in
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at h3in
      rcases h3in with h | h | h | ⟨_, h⟩ <;> omega
    exact h1_2inA_q3 (p := p) (sA := sA) hd12 (by clear * - hq3 hqp; omega)
      (by clear * - hd_eq hq3'; omega) (by rw [ha_eq, hq3'])
      hb_i.1 hc_i.1 hb_i.2.1 hb_i.2.2 hc_i.2.1 hc_i.2.2
      (by clear * - hcards ha_card hd_eq hq3'; omega) hboth1 hmulti1 hno_bt
  rcases hcase with h3in | ⟨hc4_lt, hsBC, hnot_c1B, hnot_c1C, hnot_sp1⟩
  · exact do_q3 h3in
  · by_cases h3in : 3 ∈ a
    · exact do_q3 h3in
    · have hq4 : 4 ≤ q := by
        by_contra hlt; have hq3' : q = 3 := by omega
        exact h3in (by rw [ha_eq, hq3']; simp)
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp4 : p = 4 ∧ q = 4 := by omega
        have hcnt4 : a.count 4 = 2 := by
          rw [ha_eq, hp4.1, hp4.2, Multiset.count_cons_self, Multiset.count_cons_self,
            Multiset.count_cons_of_ne (by decide), Multiset.count_replicate]
          simp only [show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
        omega
      have hsA0 : sA = 0 → 1 ≤ b.count 1 ∧ 1 ≤ c.count 1 := by
        intro h0
        have ha0 : 1 ∉ a := Multiset.count_eq_zero.mp (by omega)
        rcases hboth1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hb1, hc1⟩
        · exact absurd h ha0
        · exact absurd h ha0
        · exact ⟨Multiset.count_pos.mpr hb1, Multiset.count_pos.mpr hc1⟩
      have h3_1s : 3 ≤ 2 * sA + b.count 1 + c.count 1 := by
        by_cases h0 : sA = 0
        · have ⟨hb1, hc1⟩ := hsA0 h0
          rcases hmulti1 with ha2 | hb2 | hc2 <;> omega
        · omega
      rcases h1_2inA_generic_sbc2 hd12 hq4 hqp hp5 hd_eq hb_i.1 hc_i.1
          hb_i.2.1 hc_i.2.1 hb_i.2.2 hc_i.2.2 hsBC hsA0 h3_1s (by omega)
          hnot_c1B hnot_c1C hnot_sp1 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, ha_eq], hfy, hfz, hxyz, htr⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1.solution_impl
