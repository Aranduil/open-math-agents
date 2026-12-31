import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1

-- Higher-Genus r(a) = 2 Both-Const+1 m = 1, n >= 2 (H3.R1.H2.R1.H3)
-- Credit: @pokemonlover1234
--
-- Proves H3.R1.H2.R1.H3: higher-genus (h >= 2) constellations with a = {p, q, 1^s} (4 <= q <= p),
-- b = {w^k, 1}, c = {v^j, 1^n} with w + v >= 7 and n >= 2.
-- Splits s = 1, w | p (k = 2 direct, v >= q direct p-side, v < q via Mode A/B2/opWB)
-- and non-divisible cases (Mode A/B2 Golden Crossing with boundary gap2 analysis).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H3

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

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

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

private lemma h3_const1_sum_add_2w {d w k m : ℕ} (hk2 : 2 ≤ k) (hsum : w * k + m = d) :
    (List.replicate m 1 ++ List.replicate (k - 2) w).sum + 2 * w = d := by
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have h1 := h3_pred2_mul_add (a := k) (b := w) hk2
  have h2 : k * w = w * k := mul_comm k w
  omega

private lemma h3_const1_head {a b w : ℕ} (ha1 : 1 ≤ a) :
    (List.replicate a 1 ++ List.replicate b w)[0]'(by simp; omega) = 1 := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private lemma h3_const1_coe_cons_w {w k m : ℕ} (hk1 : 1 ≤ k) :
    w ::ₘ ((List.replicate m 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) =
      Multiset.replicate k w + Multiset.replicate m 1 := by
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  conv_rhs => rw [show k = 1 + (k - 1) by omega]
  rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
  abel

private lemma h3_const1_coe_cons_w1 {w k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) :
    w ::ₘ (1 ::ₘ ((List.replicate (m - 1) 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ)) =
      Multiset.replicate k w + Multiset.replicate m 1 := by
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  conv_rhs => rw [show k = 1 + (k - 1) by omega, show m = 1 + (m - 1) by omega]
  rw [Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_one, Multiset.replicate_one]
  simp only [← Multiset.singleton_add]
  abel

private lemma h3_const1_coe_cons_2w {w k m : ℕ} (hk2 : 2 ≤ k) :
    w ::ₘ w ::ₘ ((List.replicate m 1 ++ List.replicate (k - 2) w : List ℕ) : Multiset ℕ) =
      Multiset.replicate k w + Multiset.replicate m 1 := by
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  conv_rhs => rw [show k = 1 + 1 + (k - 2) by omega]
  rw [Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_one]
  simp only [← Multiset.singleton_add]
  abel

private lemma h3_const1_pred_mul_mod {u x : ℕ} (hu3 : 3 ≤ u) (hx1 : 1 ≤ x) :
    ((u - 1) * x - 1) % (u - 1) = u - 2 := by
  have h1 := h3_mul_pred_add (a := u - 1) (b := x) hx1
  have h2 : (u - 1) * x - 1 = (u - 1) * (x - 1) + (u - 2) := by omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma h3_const1_gcMaxK_lock {a b u t : ℕ}
    (hu3 : 3 ≤ u) (ht2 : 2 ≤ t)
    (ht_hi : t + 1 ≤ (List.replicate a 1 ++ List.replicate b u).sum + (u - 1) - 1)
    (hmod_u : (t - 1 - gcMaxK (List.replicate a 1 ++ List.replicate b u) u t) % (u - 1) = u - 2) :
    gcMaxK (List.replicate a 1 ++ List.replicate b u) u (t + 1) =
      gcMaxK (List.replicate a 1 ++ List.replicate b u) u t := by
  set L := List.replicate a 1 ++ List.replicate b u
  set k0 := gcMaxK L u t
  have hkM := gcMaxK_spec (L := L) (w := u) (t := t) (by omega) (by omega) (by omega)
  have hkM1 := gcMaxK_spec (L := L) (w := u) (t := t + 1) (by omega) (by omega) (by omega)
  have hmono := gcMaxK_mono (L := L) (w := u) (by omega) (by omega : 1 ≤ t) (by omega : t ≤ t + 1) (by omega)
  by_contra hne
  have hk_lt : k0 < L.length := by have := hkM1.1; omega
  have hbig := hkM.2.2 (k0 + 1) (by omega) (by omega)
  have hle1 : minSum L (k0 + 1) + 1 ≤ t + 1 :=
    le_trans (Nat.add_le_add_right (minSum_mono L (show k0 + 1 ≤ gcMaxK L u (t + 1) by omega)) 1) hkM1.2.1
  have hmn_eq : minSum L (k0 + 1) = t := by omega
  have hmn_mod := minSum_mod_of_1w hu3 (fun x hx => sh_const1_list_mem hx) (show k0 + 1 ≤ L.length by omega)
  rw [hmn_eq] at hmn_mod
  have hk0_le : k0 ≤ t - 1 := by
    have := minSum_ge_k (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
      (show k0 + 1 ≤ L.length by omega)
    omega
  have h1' : (t - k0) % (u - 1) = 0 := by
    rw [show t - k0 = (t - 1 - k0) + 1 by omega, Nat.add_mod, hmod_u,
      show 1 % (u - 1) = 1 from Nat.mod_eq_of_lt (by omega), show u - 2 + 1 = u - 1 by omega, Nat.mod_self]
  have h2' := mod_eq_of_sub_mod_zero (by omega : k0 ≤ t) h1'
  exact add_mod_ne_self (a := k0) (d := 1) (m := u - 1) le_rfl (by omega) (hmn_mod.symm.trans h2'.symm)

/-- Closed-form `div`/`mod` subset split on `List.replicate a 1 ++ List.replicate b w` (`3 ≤ w`).
    Works for any `a, b : ℕ` (including `a = 0`, i.e., constant `w`). -/
private lemma h3_const1_sub {a b w k t : ℕ}
    (hw3 : 3 ≤ w) (hk : k ≤ a + b)
    (hmin : minSum (List.replicate a 1 ++ List.replicate b w) k + 1 ≤ t)
    (hmax : t ≤ maxSum (List.replicate a 1 ++ List.replicate b w) k + (w - 1)) :
    ∃ (b₁ b₂ : Multiset ℕ) (w₁ : ℕ),
      ((List.replicate a 1 ++ List.replicate b w : List ℕ) : Multiset ℕ) = b₁ + b₂ ∧
      b₁.card = k ∧ w₁ + b₁.sum = t ∧
      1 ≤ w₁ ∧ w₁ ≤ w - 1 ∧ w₁ = 1 + (t - 1 - k) % (w - 1) := by
  have hmn := sh_const1_list_minSum a b w k hk
  have hmx := sh_const1_list_maxSum a b w k hk
  have hk_le_t1 : k ≤ t - 1 := by
    rw [hmn] at hmin; split_ifs at hmin with hka
    · omega
    · have : k - a ≤ w * (k - a) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  set u := (t - 1 - k) / (w - 1)
  set w₁ := 1 + (t - 1 - k) % (w - 1)
  have hdiv : (w - 1) * u + (t - 1 - k) % (w - 1) = t - 1 - k :=
    Nat.div_add_mod (t - 1 - k) (w - 1)
  have hmod_lt : (t - 1 - k) % (w - 1) < w - 1 := Nat.mod_lt _ (by omega)
  have hu_le_k : u ≤ k := by
    rw [hmx] at hmax; split_ifs at hmax with hkb
    · have hwk := h3_pred_mul_add (a := w) (b := k) (by omega)
      have hle : (w - 1) * u ≤ (w - 1) * k + (w - 2) := by clear * - hdiv hmax hwk hk_le_t1 hw3; omega
      by_contra hgt; push Not at hgt
      have h1 : (w - 1) * (k + 1) ≤ (w - 1) * u := Nat.mul_le_mul_left _ hgt
      rw [mul_add, mul_one] at h1; omega
    · have hwb := h3_pred_mul_add (a := w) (b := b) (by omega)
      have hle : (w - 1) * u ≤ (w - 1) * b + (w - 2) := by clear * - hdiv hmax hwb hk_le_t1 hw3 hkb; omega
      have hub : u ≤ b := by
        by_contra hgt; push Not at hgt
        have h1 : (w - 1) * (b + 1) ≤ (w - 1) * u := Nat.mul_le_mul_left _ hgt
        rw [mul_add, mul_one] at h1; omega
      omega
  have hu_le_b : u ≤ b := by
    rw [hmx] at hmax; split_ifs at hmax with hkb
    · omega
    · have hwb := h3_pred_mul_add (a := w) (b := b) (by omega)
      have hle : (w - 1) * u ≤ (w - 1) * b + (w - 2) := by clear * - hdiv hmax hwb hk_le_t1 hw3 hkb; omega
      by_contra hgt; push Not at hgt
      have h1 : (w - 1) * (b + 1) ≤ (w - 1) * u := Nat.mul_le_mul_left _ hgt
      rw [mul_add, mul_one] at h1; omega
  have hku_le_a : k - u ≤ a := by
    rw [hmn] at hmin; split_ifs at hmin with hka
    · exact le_trans (Nat.sub_le k u) hka
    · have hwka := h3_pred_mul_add (a := w) (b := k - a) (by omega)
      have hle : (w - 1) * (k - a) ≤ t - 1 - k := by clear * - hmin hwka hw3 hka; omega
      have hkau : k - a ≤ u := by
        by_contra hlt; push Not at hlt
        have h1 : (w - 1) * (u + 1) ≤ (w - 1) * (k - a) := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one] at h1; omega
      omega
  refine ⟨Multiset.replicate u w + Multiset.replicate (k - u) 1,
    Multiset.replicate (b - u) w + Multiset.replicate (a - (k - u)) 1, w₁, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [← Multiset.coe_add, Multiset.coe_replicate]
    have hb_eq : Multiset.replicate b w = Multiset.replicate u w + Multiset.replicate (b - u) w := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hu_le_b]
    have ha_eq : Multiset.replicate a 1 = Multiset.replicate (k - u) 1 + Multiset.replicate (a - (k - u)) 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hku_le_a]
    rw [hb_eq, ha_eq]; abel
  · simp only [Multiset.card_add, Multiset.card_replicate]; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hwu := h3_pred_mul_add (a := w) (b := u) (by omega)
    have hcomm : u * w = w * u := mul_comm u w
    clear * - hwu hcomm hdiv hk_le_t1 hu_le_k hmin; omega
  · omega
  · omega

/-- Single-point split runner for two `const+1` lists at `(d1, kc)`. -/
private lemma h3_const1_const1_run_at {a1 b1 w a2 b2 v d_lo d_hi sb target d1 kc : ℕ}
    {Lb Lc : List ℕ}
    (hLb : Lb = List.replicate a1 1 ++ List.replicate b1 w)
    (hLc : Lc = List.replicate a2 1 ++ List.replicate b2 v)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd1l : d_lo ≤ d1) (hd1h : d1 ≤ d_hi) (hsb_lo : sb + 1 ≤ d1)
    (hb_hi : d1 ≤ Lb.sum + (w - 1) + sb)
    (hc_hi : d1 ≤ Lc.sum + (v - 1))
    (hkb_l : gcMinK Lb w (d1 - sb) ≤ target - kc)
    (hkb_h : target - kc ≤ gcMaxK Lb w (d1 - sb))
    (hkc_l : gcMinK Lc v d1 ≤ kc)
    (hkc_h : kc ≤ gcMaxK Lc v d1)
    (hkc_t : kc ≤ target)
    (hup : d1 = d_hi → 1 + (d1 - sb - 1 - (target - kc)) % (w - 1) ≥ 2 ∨ 1 + (d1 - 1 - kc) % (v - 1) ≥ 2)
    (hdn : d1 = d_lo → 1 + (d1 - sb - 1 - (target - kc)) % (w - 1) ≤ w - 2 ∨ 1 + (d1 - 1 - kc) % (v - 1) ≤ v - 2) :
    ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      d_lo ≤ d1' ∧ d1' ≤ d_hi ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧
      (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧ w₁ + sb + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧ 1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  subst hLb; subst hLc
  set Lb := List.replicate a1 1 ++ List.replicate b1 w
  set Lc := List.replicate a2 1 ++ List.replicate b2 v
  have hLb_len : Lb.length = a1 + b1 := by simp [Lb]
  have hLc_len : Lc.length = a2 + b2 := by simp [Lc]
  set kb := target - kc
  have hbm := gcMinK_spec (L := Lb) (w := w) (t := d1 - sb) (by clear * - hb_hi; omega)
  have hbM := gcMaxK_spec (L := Lb) (w := w) (t := d1 - sb) (by clear * - hw3; omega)
    (by clear * - hsb_lo; omega) (by clear * - hb_hi hw3; omega)
  have hcm := gcMinK_spec (L := Lc) (w := v) (t := d1) (by clear * - hc_hi; omega)
  have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by clear * - hv3; omega)
    (by clear * - hsb_lo; omega) (by clear * - hc_hi hv3; omega)
  have hkb_len : kb ≤ a1 + b1 := by have := hbM.1; clear * - this hkb_h hLb_len; omega
  have hkc_len : kc ≤ a2 + b2 := by have := hcM.1; clear * - this hkc_h hLc_len; omega
  have hb_mn : minSum Lb kb + 1 ≤ d1 - sb :=
    le_trans (Nat.add_le_add_right (minSum_mono Lb hkb_h) 1) hbM.2.1
  have hb_mx : d1 - sb ≤ maxSum Lb kb + (w - 1) :=
    le_trans hbm.2.1 (Nat.add_le_add_right (maxSum_mono Lb hkb_l) (w - 1))
  have hc_mn : minSum Lc kc + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lc hkc_h) 1) hcM.2.1
  have hc_mx : d1 ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm.2.1 (Nat.add_le_add_right (maxSum_mono Lc hkc_l) (v - 1))
  rcases h3_const1_sub hw3 hkb_len hb_mn hb_mx with ⟨b₁, b₂, w₁, hb_eq, hb_c, hb_s, hw1_l, hw1_h, hw1_e⟩
  rcases h3_const1_sub hv3 hkc_len hc_mn hc_mx with ⟨c₁, c₂, v₁, hc_eq, hc_c, hc_s, hv1_l, hv1_h, hv1_e⟩
  have hsb1 : w₁ + (sb + b₁.sum) = d1 := by clear * - hb_s hsb_lo; omega
  rcases sh_shift_step (p := d_lo) (s := d_hi - d_lo) hw3 hv3 hwv7 hd1l (by clear * - hd1l hd1h; omega)
    hw1_l hw1_h hv1_l hv1_h hsb1 hc_s
    (fun ⟨h1, h2⟩ => by
      by_contra hge
      have heq : d1 = d_hi := by clear * - hd1l hd1h hge; omega
      rcases hup heq with h | h <;> (clear * - h h1 h2 hw1_e hv1_e; omega))
    (fun ⟨h1, h2⟩ => by
      by_contra hle
      have heq : d1 = d_lo := by clear * - hd1l hle; omega
      rcases hdn heq with h | h <;> (clear * - h h1 h2 hw1_e hv1_e hw3 hv3; omega)) with
    ⟨d1', w₁', w₂', v₁', v₂', hd1l', hd1h', hsb', hsc', hww, hvv, hw1l', hw2l', hv1l', hv2l', h31, h32⟩
  exact ⟨d1', b₁, b₂, c₁, c₂, w₁', w₂', v₁', v₂', hd1l', by clear * - hd1l hd1h hd1h'; omega, hb_eq, hc_eq,
    by clear * - hb_c hc_c hkc_t; omega, by clear * - hsb'; omega, hsc', hww, hvv, hw1l', hw2l', hv1l', hv2l', h31, h32⟩

/-- Gap lower bound on `List.replicate m 1 ++ List.replicate (k - 1) w` when `2 ≤ m`:
    always `gcMinK Lb w p + 1 ≤ gcMaxK Lb w (p + s)`, and equality forces
    `m = 2 ∧ 1 ≤ kbm ∧ kbm ≤ k ∧ w * kbm ≤ p ∧ p + s ≤ w * kbm + 2`. -/
private lemma h3_const1_m2_gap1 {d p q s w k m : ℕ}
    (hp2 : 2 ≤ p) (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hm2 : 2 ≤ m) (hsum : w * k + m = d) :
    let Lb := List.replicate m 1 ++ List.replicate (k - 1) w
    gcMinK Lb w p + 1 ≤ gcMaxK Lb w (p + s) ∧
    (gcMaxK Lb w (p + s) = gcMinK Lb w p + 1 →
      m = 2 ∧ 1 ≤ gcMinK Lb w p ∧ gcMinK Lb w p ≤ k ∧
      w * gcMinK Lb w p ≤ p ∧ p + s ≤ w * gcMinK Lb w p + 2) := by
  set Lb := List.replicate m 1 ++ List.replicate (k - 1) w
  have hlen : Lb.length = m + (k - 1) := by simp [Lb]
  have hLsum : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsum
  have hhi_b : p + s ≤ Lb.sum + (w - 1) := by omega
  have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := p) (by omega)
  have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  set kbm := gcMinK Lb w p
  set kbM := gcMaxK Lb w (p + s)
  have hwk_pred : w * (k - 1) + w = w * k := h3_mul_pred_add (by omega)
  have hkbm_le2 : kbm + 2 ≤ Lb.length := by
    by_contra hgt; push Not at hgt
    have hlt := hbm_sp.2.2 (Lb.length - 2) (by omega)
    have hmx := sh_const1_list_maxSum m (k - 1) w (Lb.length - 2) (by omega)
    rw [hmx] at hlt; split_ifs at hlt with h1
    · have hlen2 : Lb.length - 2 = k - 1 := by omega
      rw [hlen2] at hlt
      clear * - hlt hwk_pred hsum hpqs hq4 hs1 hm2 hk2 hw3 hlen h1; omega
    · clear * - hlt hwk_pred hsum hpqs hq4 hs1 hm2 hk2 hw3 hlen h1; omega
  have hgap1 : kbm + 1 ≤ kbM := by
    by_contra hlt; push Not at hlt
    have hbig := hbM_sp.2.2 (kbm + 1) (by omega) (by omega)
    have hmn := sh_const1_list_minSum m (k - 1) w (kbm + 1) (by omega)
    rw [hmn] at hbig; split_ifs at hbig with hka
    · by_cases hk0 : kbm = 0
      · rw [hk0] at hbig; clear * - hbig hp2 hs1; omega
      · have hprev := hbm_sp.2.2 (kbm - 1) (by omega)
        have hmx := sh_const1_list_maxSum m (k - 1) w (kbm - 1) (by omega)
        rw [hmx] at hprev; split_ifs at hprev with hkb
        · have h1 := h3_mul_pred_add (a := w) (b := kbm) (by omega)
          have h2 : 3 * kbm ≤ w * kbm := Nat.mul_le_mul_right kbm hw3
          clear * - hprev hbig h1 h2 hw3 hs1 hk0; omega
        · have h2 : 3 * k ≤ w * k := Nat.mul_le_mul_right k hw3
          clear * - hprev hbig hwk_pred h2 hw3 hs1 hk2 hkb; omega
    · have hk0 : 1 ≤ kbm := by omega
      have hprev := hbm_sp.2.2 (kbm - 1) (by omega)
      have hmx := sh_const1_list_maxSum m (k - 1) w (kbm - 1) (by omega)
      rw [hmx] at hprev; split_ifs at hprev with hkb
      · have h1 := h3_mul_pred_add (a := w) (b := kbm) (by omega)
        have hsplit : w * kbm = w * (kbm + 1 - m) + w * (m - 1) := by
          rw [← mul_add, show kbm + 1 - m + (m - 1) = kbm by omega]
        have hwm : 3 * (m - 1) ≤ w * (m - 1) := Nat.mul_le_mul_right (m - 1) hw3
        clear * - hprev hbig h1 hsplit hwm hw3 hm2 hs1; omega
      · have ht2 : 2 ≤ k + m - 1 - kbm := by clear * - hkbm_le2 hlen hk2; omega
        set t := k + m - 1 - kbm
        have hsplit : w * k = w * (kbm + 1 - m) + w * t := by
          rw [← mul_add, show kbm + 1 - m + t = k by omega]
        have hwt : 3 * t ≤ w * t := Nat.mul_le_mul_right t hw3
        clear * - hprev hbig hwk_pred hsplit hwt ht2 hw3 hm2 hk2 hs1 hkb; omega
  refine ⟨hgap1, fun heq => ?_⟩
  have hbig2 := hbM_sp.2.2 (kbm + 2) hkbm_le2 (by omega)
  have hmn2 := sh_const1_list_minSum m (k - 1) w (kbm + 2) (by omega)
  rw [hmn2] at hbig2; split_ifs at hbig2 with hka
  · by_cases hk0 : kbm = 0
    · exfalso; rw [hk0] at hbig2; clear * - hbig2 hp2 hs1; omega
    · exfalso
      have hprev := hbm_sp.2.2 (kbm - 1) (by omega)
      have hmx := sh_const1_list_maxSum m (k - 1) w (kbm - 1) (by omega)
      rw [hmx] at hprev; split_ifs at hprev with hkb
      · have h1 := h3_mul_pred_add (a := w) (b := kbm) (by omega)
        have h2 : 3 * kbm ≤ w * kbm := Nat.mul_le_mul_right kbm hw3
        clear * - hprev hbig2 h1 h2 hw3 hs1 hk0; omega
      · have h2 : 3 * k ≤ w * k := Nat.mul_le_mul_right k hw3
        clear * - hprev hbig2 hwk_pred h2 hw3 hs1 hk2 hkb; omega
  · have hk0 : 1 ≤ kbm := by omega
    have hprev := hbm_sp.2.2 (kbm - 1) (by omega)
    have hmx := sh_const1_list_maxSum m (k - 1) w (kbm - 1) (by omega)
    rw [hmx] at hprev; split_ifs at hprev with hkb
    · have h1 := h3_mul_pred_add (a := w) (b := kbm) (by omega)
      have hw_le_p : w * kbm ≤ p := by clear * - hprev h1 hw3; omega
      have hm_eq : m = 2 := by
        by_contra hne
        have hm3 : 3 ≤ m := by omega
        have hsplit : w * kbm = w * (kbm + 2 - m) + w * (m - 2) := by
          rw [← mul_add, show kbm + 2 - m + (m - 2) = kbm by omega]
        have hwm : 3 * (m - 2) ≤ w * (m - 2) := Nat.mul_le_mul_right (m - 2) hw3
        clear * - hbig2 hw_le_p hsplit hwm hm3 hs1; omega
      have hps_le : p + s ≤ w * kbm + 2 := by
        rw [hm_eq, show kbm + 2 - 2 = kbm by omega] at hbig2; omega
      exact ⟨hm_eq, hk0, by omega, hw_le_p, hps_le⟩
    · exfalso
      have ht1 : 1 ≤ k + m - 2 - kbm := by clear * - hkbm_le2 hlen hk2; omega
      set t := k + m - 2 - kbm
      have hsplit : w * k = w * (kbm + 2 - m) + w * t := by
        rw [← mul_add, show kbm + 2 - m + t = k by omega]
      have hwt : 3 * t ≤ w * t := Nat.mul_le_mul_right t hw3
      clear * - hprev hbig2 hwk_pred hsplit hwt ht1 hw3 hm2 hk2 hs1 hkb; omega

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

/-- Pointwise `gcMinK + 1 ≤ gcMaxK` for `List.replicate a 1 ++ List.replicate b w` when `2 ≤ a`. -/
private lemma h3_const1_ge2_pt_gap {a b w t : ℕ}
    (ha2 : 2 ≤ a) (hw3 : 3 ≤ w) (ht2 : 2 ≤ t)
    (ht_hi : t ≤ (List.replicate a 1 ++ List.replicate b w).sum + (w - 1) - 1) :
    let L := List.replicate a 1 ++ List.replicate b w
    gcMinK L w t + 1 ≤ gcMaxK L w t := by
  set L := List.replicate a 1 ++ List.replicate b w
  have hlen : L.length = a + b := by simp [L]
  have hLsum : L.sum = a + b * w := by simp [L, List.sum_replicate, smul_eq_mul]
  have hbm := gcMinK_spec (L := L) (w := w) (t := t) (by omega)
  have hbM := gcMaxK_spec (L := L) (w := w) (t := t) (by omega) (by omega) (by omega)
  set k := gcMinK L w t
  have hk_lt : k < L.length := by
    by_contra hge; have hke : k = L.length := by omega
    have hlt := hbm.2.2 (L.length - 1) (by omega)
    have hmx := sh_const1_list_maxSum a b w (L.length - 1) (by omega)
    rw [hmx] at hlt; split_ifs at hlt with h1
    · omega
    · have hcomm : w * b = b * w := mul_comm w b
      clear * - hlt hLsum hcomm ha2 hw3 hlen ht_hi; omega
  by_contra hlt; push Not at hlt
  have hbig := hbM.2.2 (k + 1) (by omega) (by omega)
  have hmn := sh_const1_list_minSum a b w (k + 1) (by omega)
  rw [hmn] at hbig; split_ifs at hbig with hka
  · by_cases hk0 : k = 0
    · rw [hk0] at hbig; omega
    · have hprev := hbm.2.2 (k - 1) (by omega)
      have hmx := sh_const1_list_maxSum a b w (k - 1) (by omega)
      rw [hmx] at hprev; split_ifs at hprev with hkb
      · have h1 := h3_mul_pred_add (a := w) (b := k) (by omega)
        have h2 : 3 * k ≤ w * k := Nat.mul_le_mul_right k hw3
        clear * - hprev hbig h1 h2 hw3 hk0; omega
      · have h1 : b ≤ w * b := Nat.le_mul_of_pos_left b (by omega)
        clear * - hprev hbig h1 hw3 hkb; omega
  · have hk0 : 1 ≤ k := by omega
    have hprev := hbm.2.2 (k - 1) (by omega)
    have hmx := sh_const1_list_maxSum a b w (k - 1) (by omega)
    rw [hmx] at hprev; split_ifs at hprev with hkb
    · have h1 := h3_mul_pred_add (a := w) (b := k) (by omega)
      have hsplit : w * k = w * (k + 1 - a) + w * (a - 1) := by
        rw [← mul_add, show k + 1 - a + (a - 1) = k by omega]
      have hwa : 3 * (a - 1) ≤ w * (a - 1) := Nat.mul_le_mul_right (a - 1) hw3
      clear * - hprev hbig h1 hsplit hwa hw3 ha2; omega
    · set r := a + b - k
      have hr1 : 1 ≤ r := by clear * - hk_lt hlen; omega
      have hsplit : w * b = w * (k + 1 - a) + w * (r - 1) := by
        rw [← mul_add, show k + 1 - a + (r - 1) = b by omega]
      have hwr : 3 * (r - 1) ≤ w * (r - 1) := Nat.mul_le_mul_right (r - 1) hw3
      clear * - hprev hbig hsplit hwr hr1 hw3 ha2 hkb; omega

/-- Range GC split for TWO `const+1` lists `Lb = 1^{a1} + w^{b1}` (`2 ≤ a1`) and
    `Lc = 1^{a2} + v^{b2}` (`2 ≤ a2`) with `7 ≤ w + v` on `[d_lo, d_hi]` (`d_lo < d_hi`).
    Handles both strict interior (`lo < target < hi`) and valid endpoint targets (`target = lo` or `hi`). -/
private lemma h3_gc_const1_const1_ge2 {a1 b1 w a2 b2 v d_lo d_hi sb target : ℕ}
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lt : d_lo < d_hi) (hsb_lo : sb + 2 ≤ d_lo)
    (hhi_b : d_hi ≤ (List.replicate a1 1 ++ List.replicate b1 w).sum + (w - 1) - 1 + sb)
    (hhi_c : d_hi ≤ (List.replicate a2 1 ++ List.replicate b2 v).sum + (v - 1) - 1)
    (hlo : gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo ≤ target)
    (hhi : target ≤ gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi)
    (hright_ok : gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi = target →
      1 + (d_hi - sb - 1 - gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb)) % (w - 1) ≥ 2 ∨
      1 + (d_hi - 1 - gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi) % (v - 1) ≥ 2)
    (hleft_ok : gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo = target →
      1 + (d_lo - sb - 1 - gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb)) % (w - 1) ≤ w - 2 ∨
      1 + (d_lo - 1 - gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo) % (v - 1) ≤ v - 2) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate a1 1 ++ List.replicate b1 w : List ℕ) : Multiset ℕ) = b₁ + b₂ ∧
      ((List.replicate a2 1 ++ List.replicate b2 v : List ℕ) : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  classical
  set Lb := List.replicate a1 1 ++ List.replicate b1 w
  set Lc := List.replicate a2 1 ++ List.replicate b2 v
  have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise a1 b1 w (by clear * - hw3; omega)
  have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hble : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLb_ne : Lb ≠ [] := by intro h; have := congrArg List.length h; simp [Lb] at this; omega
  have hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = 1 := h3_const1_head (by clear * - ha1; omega)
  have hgb_at : ∀ t, 2 ≤ t → t ≤ d_hi - sb → gcMinK Lb w t + 1 ≤ gcMaxK Lb w t := fun t h1 h2 =>
    h3_const1_ge2_pt_gap ha1 hw3 h1 (by change t ≤ Lb.sum + (w - 1) - 1; clear * - h2 hhi_b; omega)
  have hgc_at : ∀ t, 2 ≤ t → t ≤ d_hi → gcMinK Lc v t + 1 ≤ gcMaxK Lc v t := fun t h1 h2 =>
    h3_const1_ge2_pt_gap ha2 hv3 h1 (by change t ≤ Lc.sum + (v - 1) - 1; clear * - h2 hhi_c; omega)
  have hhb_at : ∀ d1, d1 ≤ d_hi → d1 ≤ Lb.sum + (w - 1) + sb := fun d1 h1 => by clear * - h1 hhi_b; omega
  have hhc_at : ∀ d1, d1 ≤ d_hi → d1 ≤ Lc.sum + (v - 1) := fun d1 h1 => by clear * - h1 hhi_c; omega
  by_cases hlo_eq : gcMinK Lb w (d_lo - sb) + gcMinK Lc v d_lo = target
  · have hgb := hgb_at (d_lo - sb) (by clear * - hsb_lo; omega) (by clear * - hd_lt; omega)
    have hgc := hgc_at d_lo (by clear * - hsb_lo; omega) (le_of_lt hd_lt)
    refine h3_const1_const1_run_at (kc := gcMinK Lc v d_lo) (rfl : Lb = _) (rfl : Lc = _)
      hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by clear * - hsb_lo; omega)
      (hhb_at d_lo (le_of_lt hd_lt)) (hhc_at d_lo (le_of_lt hd_lt))
      (by clear * - hlo_eq; omega) (by clear * - hlo_eq hgb; omega)
      le_rfl (by clear * - hgc; omega) (by clear * - hlo_eq; omega)
      (fun h => by clear * - hd_lt h; omega) ?_
    intro _; rw [show target - gcMinK Lc v d_lo = gcMinK Lb w (d_lo - sb) by clear * - hlo_eq; omega]
    exact hleft_ok hlo_eq
  · by_cases hhi_eq : gcMaxK Lb w (d_hi - sb) + gcMaxK Lc v d_hi = target
    · have hgb := hgb_at (d_hi - sb) (by clear * - hsb_lo hd_lt; omega) le_rfl
      have hgc := hgc_at d_hi (by clear * - hsb_lo hd_lt; omega) le_rfl
      refine h3_const1_const1_run_at (kc := gcMaxK Lc v d_hi) (rfl : Lb = _) (rfl : Lc = _)
        hw3 hv3 hwv7 (le_of_lt hd_lt) le_rfl (by clear * - hsb_lo hd_lt; omega)
        (hhb_at d_hi le_rfl) (hhc_at d_hi le_rfl)
        (by clear * - hhi_eq hgb; omega) (by clear * - hhi_eq; omega)
        (by clear * - hgc; omega) le_rfl (by clear * - hhi_eq; omega)
        ?_ (fun h => by clear * - hd_lt h; omega)
      intro _; rw [show target - gcMaxK Lc v d_hi = gcMaxK Lb w (d_hi - sb) by clear * - hhi_eq; omega]
      exact hright_ok hhi_eq
    · have hlo_lt : gcMinK Lb w (d_lo - sb) + gcMinK Lc v d_lo < target := by clear * - hlo hlo_eq; omega
      have hhi_gt : target < gcMaxK Lb w (d_hi - sb) + gcMaxK Lc v d_hi := by clear * - hhi hhi_eq; omega
      rcases exists_max_below (P := fun t => gcMinK Lb w (t - sb) + gcMinK Lc v t < target)
        (le_of_lt hd_lt) hlo_lt with ⟨d1, hd1_lo, hd1_hi, hfl_lt, hmax_d1⟩
      have hfu : target ≤ gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1 := by
        by_cases htop : d1 = d_hi
        · rw [htop]; clear * - hhi_gt; omega
        · have hge : target ≤ gcMinK Lb w (d1 + 1 - sb) + gcMinK Lc v (d1 + 1) :=
            le_of_not_gt (hmax_d1 (by clear * - hd1_hi htop; omega))
          rw [show d1 + 1 - sb = d1 - sb + 1 by clear * - hsb_lo hd1_lo; omega] at hge
          have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d1 - sb) (by clear * - hw3; omega) hble
            (by rw [hLb_hd]; clear * - hw3; omega) (by clear * - hsb_lo hd1_lo; omega)
            (by clear * - hd1_hi htop hhi_b hsb_lo hd1_lo; omega)
          have h2 := gcMinK_step_le hcp (w := v) (t := d1) (by clear * - hd1_hi htop hhi_c; omega)
          have h3 := hgc_at d1 (by clear * - hsb_lo hd1_lo; omega) hd1_hi
          clear * - hge h1 h2 h3; omega
      have hgb := hgb_at (d1 - sb) (by clear * - hsb_lo hd1_lo; omega) (by clear * - hd1_hi; omega)
      have hgc := hgc_at d1 (by clear * - hsb_lo hd1_lo; omega) hd1_hi
      set kc_lo := max (gcMinK Lc v d1) (target - gcMaxK Lb w (d1 - sb))
      set kc_hi := min (gcMaxK Lc v d1) (target - gcMinK Lb w (d1 - sb))
      by_cases hd_hi : d1 = d_hi
      · have hkc_lt : kc_lo < kc_hi := by
          dsimp only [kc_lo, kc_hi]; rw [hd_hi] at hfl_lt hgb hgc ⊢; clear * - hfl_lt hhi_gt hgb hgc; omega
        by_cases hok0 : 1 + (d1 - sb - 1 - (target - kc_lo)) % (w - 1) ≥ 2 ∨ 1 + (d1 - 1 - kc_lo) % (v - 1) ≥ 2
        · exact h3_const1_const1_run_at (kc := kc_lo) (rfl : Lb = _) (rfl : Lc = _)
            hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
            (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
            (by dsimp only [kc_lo, kc_hi] at hkc_lt ⊢; clear * - hkc_lt hfl_lt hfu hgb hgc; omega)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (le_max_left _ _)
            (le_trans (le_of_lt hkc_lt) (min_le_left _ _))
            (by dsimp only [kc_lo, kc_hi] at hkc_lt ⊢; clear * - hkc_lt hfl_lt hfu hgb hgc; omega)
            (fun _ => hok0) (fun h => by clear * - hd_hi hd_lt h; omega)
        · push Not at hok0; rcases hok0 with ⟨hok0_w, hok0_v⟩
          refine h3_const1_const1_run_at (kc := kc_lo + 1) (rfl : Lb = _) (rfl : Lc = _)
            hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
            (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
            (by dsimp only [kc_lo, kc_hi] at hkc_lt ⊢; clear * - hkc_lt hfl_lt hfu hgb hgc; omega)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (by dsimp only [kc_lo]; clear * - hkc_lt; omega)
            (by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega)
            (by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega)
            ?_ (fun h => by clear * - hd_hi hd_lt h; omega)
          intro _; right
          have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by clear * - hv3; omega)
            (by clear * - hsb_lo hd1_lo; omega) (by clear * - hd1_hi hhi_c hv3; omega)
          have hkc1_le_M : kc_lo + 1 ≤ gcMaxK Lc v d1 := by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega
          have hkc1_le : kc_lo + 1 ≤ d1 - 1 := by
            have h1 := minSum_ge_k hcp (le_trans hkc1_le_M hcM.1)
            have h2 := le_trans (Nat.add_le_add_right (minSum_mono Lc hkc1_le_M) 1) hcM.2.1
            clear * - h1 h2; omega
          have hmod0 : (d1 - 1 - kc_lo) % (v - 1) = 0 := by clear * - hok0_v; omega
          have hne := add_mod_ne_self (a := d1 - 1 - (kc_lo + 1)) (d := 1) (m := v - 1) le_rfl (by clear * - hv3; omega)
          rw [show d1 - 1 - (kc_lo + 1) + 1 = d1 - 1 - kc_lo by clear * - hkc1_le; omega, hmod0] at hne
          clear * - hne; omega
      · by_cases hd_lo : d1 = d_lo
        · by_cases hlt_hi : target < gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1
          · have hkc_lt : kc_lo < kc_hi := by dsimp only [kc_lo, kc_hi]; clear * - hfl_lt hlt_hi hgb hgc; omega
            by_cases hok0 : 1 + (d1 - sb - 1 - (target - kc_hi)) % (w - 1) ≤ w - 2 ∨ 1 + (d1 - 1 - kc_hi) % (v - 1) ≤ v - 2
            · exact h3_const1_const1_run_at (kc := kc_hi) (rfl : Lb = _) (rfl : Lc = _)
                hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
                (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
                (by dsimp only [kc_hi]; clear * - hfl_lt hlt_hi hgb hgc; omega)
                (by dsimp only [kc_lo, kc_hi] at hkc_lt ⊢; clear * - hkc_lt hfl_lt hlt_hi hgb hgc; omega)
                (le_trans (le_max_left _ _) (le_of_lt hkc_lt))
                (min_le_left _ _)
                (by dsimp only [kc_hi]; clear * - hfl_lt hlt_hi hgb hgc; omega)
                (fun h => absurd h hd_hi) (fun _ => hok0)
            · push Not at hok0; rcases hok0 with ⟨hok0_w, hok0_v⟩
              refine h3_const1_const1_run_at (kc := kc_hi - 1) (rfl : Lb = _) (rfl : Lc = _)
                hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
                (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
                (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
                (by dsimp only [kc_lo] at hkc_lt; clear * - hkc_lt hfl_lt hlt_hi hgb hgc; omega)
                (by dsimp only [kc_lo] at hkc_lt; clear * - hkc_lt; omega)
                (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
                (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
                (fun h => absurd h hd_hi) ?_
              intro _; right
              have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by clear * - hv3; omega)
                (by clear * - hsb_lo hd1_lo; omega) (by clear * - hd1_hi hhi_c hv3; omega)
              have hkc_le_M : kc_hi ≤ gcMaxK Lc v d1 := min_le_left _ _
              have hkc_le : kc_hi ≤ d1 - 1 := by
                have h1 := minSum_ge_k hcp (le_trans hkc_le_M hcM.1)
                have h2 := le_trans (Nat.add_le_add_right (minSum_mono Lc hkc_le_M) 1) hcM.2.1
                clear * - h1 h2; omega
              have hmod_top : (d1 - 1 - kc_hi) % (v - 1) = v - 2 := by
                have := Nat.mod_lt (d1 - 1 - kc_hi) (by clear * - hv3; omega : 0 < v - 1)
                clear * - this hok0_v hv3; omega
              have h1' : (d1 - 1 - (kc_hi - 1)) % (v - 1) = 0 := by
                rw [show d1 - 1 - (kc_hi - 1) = d1 - 1 - kc_hi + 1 by clear * - hkc_le hkc_lt; omega,
                  Nat.add_mod, hmod_top, show 1 % (v - 1) = 1 from Nat.mod_eq_of_lt (by clear * - hv3; omega),
                  show v - 2 + 1 = v - 1 by clear * - hv3; omega, Nat.mod_self]
              clear * - h1' hv3; omega
          · have hhi_lo : gcMaxK Lb w (d_lo - sb) + gcMaxK Lc v d_lo = target := by
              rw [hd_lo] at hfu hlt_hi; clear * - hfu hlt_hi; omega
            by_cases hmid : d_lo + 1 < d_hi
            · rw [hd_lo] at hmax_d1
              have hge1 : target ≤ gcMinK Lb w (d_lo + 1 - sb) + gcMinK Lc v (d_lo + 1) :=
                le_of_not_gt (hmax_d1 hd_lt)
              have hle1 : gcMinK Lb w (d_lo + 1 - sb) + gcMinK Lc v (d_lo + 1) ≤ target := by
                rw [show d_lo + 1 - sb = d_lo - sb + 1 by clear * - hsb_lo; omega]
                have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d_lo - sb) (by clear * - hw3; omega) hble
                  (by rw [hLb_hd]; clear * - hw3; omega) (by clear * - hsb_lo; omega)
                  (by clear * - hmid hhi_b hsb_lo; omega)
                have h2 := gcMinK_step_le hcp (w := v) (t := d_lo) (by clear * - hmid hhi_c; omega)
                have h3 := hgc_at d_lo (by clear * - hsb_lo; omega) (le_of_lt hd_lt)
                clear * - h1 h2 h3 hhi_lo; omega
              have hgb1 := hgb_at (d_lo + 1 - sb) (by clear * - hsb_lo; omega) (by clear * - hmid; omega)
              have hgc1 := hgc_at (d_lo + 1) (by clear * - hsb_lo; omega) (le_of_lt hmid)
              exact h3_const1_const1_run_at (kc := gcMinK Lc v (d_lo + 1)) (rfl : Lb = _) (rfl : Lc = _)
                hw3 hv3 hwv7 (by omega) (le_of_lt hmid) (by clear * - hsb_lo; omega)
                (hhb_at (d_lo + 1) (le_of_lt hmid)) (hhc_at (d_lo + 1) (le_of_lt hmid))
                (by clear * - hge1 hle1; omega) (by clear * - hge1 hle1 hgb1; omega)
                le_rfl (by clear * - hgc1; omega) (by clear * - hge1 hle1; omega)
                (fun h => by clear * - hmid h; omega) (fun h => by clear * - h; omega)
            · have hd_succ : d_hi = d_lo + 1 := by clear * - hd_lt hmid; omega
              refine h3_const1_const1_run_at (kc := gcMaxK Lc v d_lo) (rfl : Lb = _) (rfl : Lc = _)
                hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by clear * - hsb_lo; omega)
                (hhb_at d_lo (le_of_lt hd_lt)) (hhc_at d_lo (le_of_lt hd_lt))
                (by rw [hd_lo] at hgb; clear * - hhi_lo hgb; omega) (by clear * - hhi_lo; omega)
                (by rw [hd_lo] at hgc; clear * - hgc; omega) le_rfl (by clear * - hhi_lo; omega)
                (fun h => by clear * - hd_lt h; omega) ?_
              intro _
              by_contra hno; push Not at hno; rcases hno with ⟨hno_w, hno_v⟩
              set kb := gcMaxK Lb w (d_lo - sb); set kc := gcMaxK Lc v d_lo
              have hkb_eq : target - kc = kb := by clear * - hhi_lo; omega
              rw [hkb_eq] at hno_w
              have h1 := h3_const1_gcMaxK_lock (a := a1) (b := b1) (u := w) (t := d_lo - sb)
                hw3 (by clear * - hsb_lo; omega)
                (by change d_lo - sb + 1 ≤ Lb.sum + (w - 1) - 1; clear * - hd_succ hhi_b hsb_lo; omega)
                (by change (d_lo - sb - 1 - kb) % (w - 1) = w - 2
                    have := Nat.mod_lt (d_lo - sb - 1 - kb) (by clear * - hw3; omega : 0 < w - 1)
                    clear * - this hno_w hw3; omega)
              have h2 := h3_const1_gcMaxK_lock (a := a2) (b := b2) (u := v) (t := d_lo)
                hv3 (by clear * - hsb_lo; omega)
                (by change d_lo + 1 ≤ Lc.sum + (v - 1) - 1; clear * - hd_succ hhi_c; omega)
                (by change (d_lo - 1 - kc) % (v - 1) = v - 2
                    have := Nat.mod_lt (d_lo - 1 - kc) (by clear * - hv3; omega : 0 < v - 1)
                    clear * - this hno_v hv3; omega)
              rw [hd_succ, show d_lo + 1 - sb = d_lo - sb + 1 by clear * - hsb_lo; omega] at hhi_gt
              change target < gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb + 1) +
                gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v (d_lo + 1) at hhi_gt
              rw [h1, h2] at hhi_gt
              change target < kb + kc at hhi_gt
              clear * - hhi_gt hhi_lo; omega
        · exact h3_const1_const1_run_at (kc := kc_lo) (rfl : Lb = _) (rfl : Lc = _)
            hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
            (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (le_max_left _ _)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
            (fun h => absurd h hd_hi) (fun h => absurd h hd_lo)

/-- Helper: strict-interior branch of `h3_gc_const1_const1_ge12` for `a1 = 1` at `d1 = d_lo`. -/
private lemma h3_gc_const1_const1_a1_dlo {b1 w a2 b2 v d_lo d_hi sb target : ℕ}
    (ha2 : 2 ≤ a2) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lt : d_lo < d_hi) (hsb_lo : sb + 2 ≤ d_lo)
    (hhi_b : d_hi ≤ (List.replicate 1 1 ++ List.replicate b1 w).sum + (w - 1) - 1 + sb)
    (hhi_c : d_hi ≤ (List.replicate a2 1 ++ List.replicate b2 v).sum + (v - 1) - 1)
    (hlo_not0 : d_hi = d_lo + 1 → (d_lo - sb) % w ≠ 0)
    (h1_exact : ∀ t, 2 ≤ t → t ≤ d_hi - sb →
      gcMinK (List.replicate 1 1 ++ List.replicate b1 w) w t = t / w ∧
      gcMaxK (List.replicate 1 1 ++ List.replicate b1 w) w t = (t - 2) / w + 1)
    (hfl_lt : gcMinK (List.replicate 1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo < target)
    (hfu : target ≤ gcMaxK (List.replicate 1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo)
    (hhi_gt : target < gcMaxK (List.replicate 1 1 ++ List.replicate b1 w) w (d_hi - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi)
    (hge1 : target ≤ gcMinK (List.replicate 1 1 ++ List.replicate b1 w) w (d_lo + 1 - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v (d_lo + 1)) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate 1 1 ++ List.replicate b1 w : List ℕ) : Multiset ℕ) = b₁ + b₂ ∧
      ((List.replicate a2 1 ++ List.replicate b2 v : List ℕ) : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  set Lb := List.replicate 1 1 ++ List.replicate b1 w
  set Lc := List.replicate a2 1 ++ List.replicate b2 v
  have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise 1 b1 w (by clear * - hw3; omega)
  have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
  have hble : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLb_ne : Lb ≠ [] := by intro h; have := congrArg List.length h; simp [Lb] at this
  have hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = 1 := h3_const1_head le_rfl
  have hnab : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr ⟨1, by rw [← hLb_hd]; exact List.getElem_mem _, by omega⟩
  have hgb : gcMinK Lb w (d_lo - sb) ≤ gcMaxK Lb w (d_lo - sb) :=
    gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by clear * - hd_lt hhi_b; omega) hnab
  have hgc : gcMinK Lc v d_lo + 1 ≤ gcMaxK Lc v d_lo :=
    h3_const1_ge2_pt_gap ha2 hv3 (by omega) (by change d_lo ≤ Lc.sum + (v - 1) - 1; clear * - hd_lt hhi_c; omega)
  have hhb_lo : d_lo ≤ Lb.sum + (w - 1) + sb := by clear * - hd_lt hhi_b; omega
  have hhc_lo : d_lo ≤ Lc.sum + (v - 1) := by clear * - hd_lt hhi_c; omega
  set kc_lo := max (gcMinK Lc v d_lo) (target - gcMaxK Lb w (d_lo - sb))
  set kc_hi := min (gcMaxK Lc v d_lo) (target - gcMinK Lb w (d_lo - sb))
  have hkc_lh : kc_lo ≤ kc_hi := by dsimp only [kc_lo, kc_hi]; clear * - hfl_lt hfu hgb hgc; omega
  by_cases hlt_hi : target < gcMaxK Lb w (d_lo - sb) + gcMaxK Lc v d_lo
  · by_cases hok0 : 1 + (d_lo - sb - 1 - (target - kc_hi)) % (w - 1) ≤ w - 2 ∨ 1 + (d_lo - 1 - kc_hi) % (v - 1) ≤ v - 2
    · exact h3_const1_const1_run_at (kc := kc_hi) (rfl : Lb = _) (rfl : Lc = _)
        hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by omega) hhb_lo hhc_lo
        (by dsimp only [kc_hi]; clear * - hfl_lt hlt_hi hgb hgc; omega)
        (by dsimp only [kc_lo, kc_hi] at hkc_lh ⊢; clear * - hkc_lh hfl_lt hlt_hi hgb hgc; omega)
        (le_trans (le_max_left _ _) hkc_lh) (min_le_left _ _)
        (by dsimp only [kc_hi]; clear * - hfl_lt hlt_hi hgb hgc; omega)
        (fun h => by clear * - hd_lt h; omega) (fun _ => hok0)
    · push Not at hok0; rcases hok0 with ⟨hok0_w, hok0_v⟩
      by_cases hkc_lt : kc_lo < kc_hi
      · refine h3_const1_const1_run_at (kc := kc_hi - 1) (rfl : Lb = _) (rfl : Lc = _)
          hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by omega) hhb_lo hhc_lo
          (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
          (by dsimp only [kc_lo] at hkc_lt; clear * - hkc_lt hfl_lt hlt_hi hgb hgc; omega)
          (by dsimp only [kc_lo] at hkc_lt; clear * - hkc_lt; omega)
          (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
          (by dsimp only [kc_hi]; clear * - hkc_lt; omega)
          (fun h => by clear * - hd_lt h; omega) ?_
        intro _; right
        have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d_lo) (by omega) (by omega) (by omega)
        have hkc_le_M : kc_hi ≤ gcMaxK Lc v d_lo := min_le_left _ _
        have hkc_le : kc_hi ≤ d_lo - 1 := by
          have h1 := minSum_ge_k hcp (le_trans hkc_le_M hcM.1)
          have h2 := le_trans (Nat.add_le_add_right (minSum_mono Lc hkc_le_M) 1) hcM.2.1
          clear * - h1 h2; omega
        have hmod_top : (d_lo - 1 - kc_hi) % (v - 1) = v - 2 := by
          have := Nat.mod_lt (d_lo - 1 - kc_hi) (by omega : 0 < v - 1)
          clear * - this hok0_v hv3; omega
        have h1' : (d_lo - 1 - (kc_hi - 1)) % (v - 1) = 0 := by
          rw [show d_lo - 1 - (kc_hi - 1) = d_lo - 1 - kc_hi + 1 by clear * - hkc_le hkc_lt; omega,
            Nat.add_mod, hmod_top, show 1 % (v - 1) = 1 from Nat.mod_eq_of_lt (by omega),
            show v - 2 + 1 = v - 1 by omega, Nat.mod_self]
        clear * - h1' hv3; omega
      · have hkb_eq : gcMinK Lb w (d_lo - sb) = gcMaxK Lb w (d_lo - sb) := by
          dsimp only [kc_lo, kc_hi] at hkc_lt; clear * - hkc_lt hfl_lt hlt_hi hgb hgc; omega
        rcases h1_exact (d_lo - sb) (by omega) (by omega) with ⟨hex01, hex02⟩
        have hmod0 : (d_lo - sb) % w = 0 := by
          have hkb_e : target - kc_hi = (d_lo - sb) / w := by
            dsimp only [kc_hi]; clear * - hfl_lt hlt_hi hgb hgc hex01 hkb_eq; omega
          have hdiv := Nat.div_add_mod (d_lo - sb) w
          have hlt := Nat.mod_lt (d_lo - sb) (by clear * - hw3; omega : 0 < w)
          by_contra hne0
          have hmod1 : (d_lo - sb) % w = 1 := by
            by_contra hne1
            have hsub : d_lo - sb - 2 = w * ((d_lo - sb) / w) + ((d_lo - sb) % w - 2) := by clear * - hdiv hne0 hne1; omega
            have : (d_lo - sb - 2) / w = (d_lo - sb) / w := by
              rw [hsub, Nat.mul_add_div (by clear * - hw3; omega : 0 < w),
                Nat.div_eq_of_lt (by clear * - hlt hne0 hne1; omega : (d_lo - sb) % w - 2 < w)]; omega
            clear * - this hex01 hex02 hkb_eq; omega
          have hwk := h3_pred_mul_add (a := w) (b := (d_lo - sb) / w) (by omega)
          have hsub : d_lo - sb - 1 - (target - kc_hi) = (w - 1) * ((d_lo - sb) / w) := by
            rw [hkb_e]; clear * - hdiv hmod1 hwk hw3; omega
          rw [hsub, Nat.mul_mod_right] at hok0_w; clear * - hok0_w hw3; omega
        by_cases hmid : d_lo + 1 < d_hi
        · rcases h1_exact (d_lo + 1 - sb) (by omega) (by omega) with ⟨hex11, _⟩
          have hlo1_b : gcMinK Lb w (d_lo + 1 - sb) = gcMinK Lb w (d_lo - sb) := by
            rw [hex01, hex11]
            have hdiv := Nat.div_add_mod (d_lo - sb) w; rw [hmod0, add_zero] at hdiv
            have h1 : d_lo + 1 - sb = w * ((d_lo - sb) / w) + 1 := by clear * - hdiv hsb_lo; omega
            rw [h1, Nat.mul_add_div (by clear * - hw3; omega : 0 < w),
              Nat.div_eq_of_lt (by clear * - hw3; omega : 1 < w)]; omega
          have hlo1_c := gcMinK_step_le hcp (w := v) (t := d_lo) (by clear * - hmid hhi_c; omega)
          have hlo1_le : gcMinK Lb w (d_lo + 1 - sb) + gcMinK Lc v (d_lo + 1) ≤ target := by
            rw [hlo1_b]; clear * - hlo1_c hfl_lt; omega
          have hgb1 : gcMinK Lb w (d_lo + 1 - sb) ≤ gcMaxK Lb w (d_lo + 1 - sb) :=
            gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by clear * - hmid hhi_b; omega) hnab
          have hgc1 : gcMinK Lc v (d_lo + 1) + 1 ≤ gcMaxK Lc v (d_lo + 1) :=
            h3_const1_ge2_pt_gap ha2 hv3 (t := d_lo + 1) (by omega)
              (by change d_lo + 1 ≤ Lc.sum + (v - 1) - 1; clear * - hmid hhi_c; omega)
          exact h3_const1_const1_run_at (kc := gcMinK Lc v (d_lo + 1)) (rfl : Lb = _) (rfl : Lc = _)
            hw3 hv3 hwv7 (by omega) (le_of_lt hmid) (by omega)
            (by clear * - hmid hhi_b; omega) (by clear * - hmid hhi_c; omega)
            (by clear * - hge1 hlo1_le; omega) (by clear * - hge1 hlo1_le hgb1; omega)
            le_rfl (by clear * - hgc1; omega) (by clear * - hge1 hlo1_le; omega)
            (fun h => by clear * - hmid h; omega) (fun h => by clear * - h; omega)
        · exact absurd hmod0 (hlo_not0 (by clear * - hd_lt hmid; omega))
  · have hhi_lo : gcMaxK Lb w (d_lo - sb) + gcMaxK Lc v d_lo = target := by clear * - hfu hlt_hi; omega
    by_cases hmid : d_lo + 1 < d_hi
    · have hle1 : gcMinK Lb w (d_lo + 1 - sb) + gcMinK Lc v (d_lo + 1) ≤ target := by
        rw [show d_lo + 1 - sb = d_lo - sb + 1 by clear * - hsb_lo; omega]
        have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d_lo - sb) (by omega) hble
          (by rw [hLb_hd]; omega) (by omega) (by clear * - hmid hhi_b hsb_lo; omega)
        have h2 := gcMinK_step_le hcp (w := v) (t := d_lo) (by clear * - hmid hhi_c; omega)
        clear * - h1 h2 hgc hhi_lo; omega
      have hgb1 : gcMinK Lb w (d_lo + 1 - sb) ≤ gcMaxK Lb w (d_lo + 1 - sb) :=
        gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by clear * - hmid hhi_b; omega) hnab
      have hgc1 : gcMinK Lc v (d_lo + 1) + 1 ≤ gcMaxK Lc v (d_lo + 1) :=
        h3_const1_ge2_pt_gap ha2 hv3 (t := d_lo + 1) (by omega)
          (by change d_lo + 1 ≤ Lc.sum + (v - 1) - 1; clear * - hmid hhi_c; omega)
      exact h3_const1_const1_run_at (kc := gcMinK Lc v (d_lo + 1)) (rfl : Lb = _) (rfl : Lc = _)
        hw3 hv3 hwv7 (by omega) (le_of_lt hmid) (by omega)
        (by clear * - hmid hhi_b; omega) (by clear * - hmid hhi_c; omega)
        (by clear * - hge1 hle1; omega) (by clear * - hge1 hle1 hgb1; omega)
        le_rfl (by clear * - hgc1; omega) (by clear * - hge1 hle1; omega)
        (fun h => by clear * - hmid h; omega) (fun h => by clear * - h; omega)
    · have hd_succ : d_hi = d_lo + 1 := by clear * - hd_lt hmid; omega
      refine h3_const1_const1_run_at (kc := gcMaxK Lc v d_lo) (rfl : Lb = _) (rfl : Lc = _)
        hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by omega) hhb_lo hhc_lo
        (by clear * - hhi_lo hgb; omega) (by clear * - hhi_lo; omega)
        (by clear * - hgc; omega) le_rfl (by clear * - hhi_lo; omega)
        (fun h => by clear * - hd_lt h; omega) ?_
      intro _; by_contra hno; push Not at hno; rcases hno with ⟨hno_w, hno_v⟩
      set kb := gcMaxK Lb w (d_lo - sb); set kc := gcMaxK Lc v d_lo
      rw [show target - kc = kb by clear * - hhi_lo; omega] at hno_w
      have h1 := h3_const1_gcMaxK_lock (a := 1) (b := b1) (u := w) (t := d_lo - sb)
        hw3 (by omega) (by change d_lo - sb + 1 ≤ Lb.sum + (w - 1) - 1; clear * - hd_succ hhi_b hsb_lo; omega)
        (by change (d_lo - sb - 1 - kb) % (w - 1) = w - 2
            have := Nat.mod_lt (d_lo - sb - 1 - kb) (by omega : 0 < w - 1); clear * - this hno_w hw3; omega)
      have h2 := h3_const1_gcMaxK_lock (a := a2) (b := b2) (u := v) (t := d_lo)
        hv3 (by omega) (by change d_lo + 1 ≤ Lc.sum + (v - 1) - 1; clear * - hd_succ hhi_c; omega)
        (by change (d_lo - 1 - kc) % (v - 1) = v - 2
            have := Nat.mod_lt (d_lo - 1 - kc) (by omega : 0 < v - 1); clear * - this hno_v hv3; omega)
      rw [hd_succ, show d_lo + 1 - sb = d_lo - sb + 1 by clear * - hsb_lo; omega] at hhi_gt
      change target < gcMaxK (List.replicate 1 1 ++ List.replicate b1 w) w (d_lo - sb + 1) +
        gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v (d_lo + 1) at hhi_gt
      rw [h1, h2] at hhi_gt
      change target < kb + kc at hhi_gt
      clear * - hhi_gt hhi_lo; omega

/-- Generalized `h3_gc_const1_const1` for `1 ≤ a1`, `2 ≤ a2` when `a1 = 1` avoids locked corners
    (`(d_hi - sb) % w ≠ 1` and `d_hi = d_lo + 1 → (d_lo - sb) % w ≠ 0`). -/
private lemma h3_gc_const1_const1_ge12 {a1 b1 w a2 b2 v d_lo d_hi sb target : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 2 ≤ a2) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lt : d_lo < d_hi) (hsb_lo : sb + 2 ≤ d_lo)
    (hhi_b : d_hi ≤ (List.replicate a1 1 ++ List.replicate b1 w).sum + (w - 1) - 1 + sb)
    (hhi_c : d_hi ≤ (List.replicate a2 1 ++ List.replicate b2 v).sum + (v - 1) - 1)
    (hhi_not1 : a1 = 1 → (d_hi - sb) % w ≠ 1)
    (hlo_not0 : a1 = 1 → d_hi = d_lo + 1 → (d_lo - sb) % w ≠ 0)
    (hlo : gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo ≤ target)
    (hhi : target ≤ gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi)
    (hright_ok : gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb) +
      gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi = target →
      1 + (d_hi - sb - 1 - gcMaxK (List.replicate a1 1 ++ List.replicate b1 w) w (d_hi - sb)) % (w - 1) ≥ 2 ∨
      1 + (d_hi - 1 - gcMaxK (List.replicate a2 1 ++ List.replicate b2 v) v d_hi) % (v - 1) ≥ 2)
    (hleft_ok : gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb) +
      gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo = target →
      1 + (d_lo - sb - 1 - gcMinK (List.replicate a1 1 ++ List.replicate b1 w) w (d_lo - sb)) % (w - 1) ≤ w - 2 ∨
      1 + (d_lo - 1 - gcMinK (List.replicate a2 1 ++ List.replicate b2 v) v d_lo) % (v - 1) ≤ v - 2) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate a1 1 ++ List.replicate b1 w : List ℕ) : Multiset ℕ) = b₁ + b₂ ∧
      ((List.replicate a2 1 ++ List.replicate b2 v : List ℕ) : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  by_cases ha1_2 : 2 ≤ a1
  · exact h3_gc_const1_const1_ge2 ha1_2 ha2 hw3 hv3 hwv7 hd_lt hsb_lo hhi_b hhi_c hlo hhi hright_ok hleft_ok
  · have ha1e : a1 = 1 := by omega
    subst ha1e
    classical
    set Lb := List.replicate 1 1 ++ List.replicate b1 w
    set Lc := List.replicate a2 1 ++ List.replicate b2 v
    have hsb : Lb.Pairwise (· ≤ ·) := sh_const1_list_pairwise 1 b1 w (by clear * - hw3; omega)
    have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
    have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega
    have hble : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
    have hLb_ne : Lb ≠ [] := by intro h; have := congrArg List.length h; simp [Lb] at this
    have hLb_hd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = 1 := h3_const1_head le_rfl
    have hnab : Lb = [] ∨ ∃ x ∈ Lb, x < w := Or.inr ⟨1, by rw [← hLb_hd]; exact List.getElem_mem _, by omega⟩
    have hLb_sum : Lb.sum = 1 + b1 * w := by simp [Lb, List.sum_replicate, smul_eq_mul]
    have hgc_at : ∀ t, 2 ≤ t → t ≤ d_hi → gcMinK Lc v t + 1 ≤ gcMaxK Lc v t := fun t h1 h2 =>
      h3_const1_ge2_pt_gap ha2 hv3 h1 (by change t ≤ Lc.sum + (v - 1) - 1; clear * - h2 hhi_c; omega)
    have hhb_at : ∀ d1, d1 ≤ d_hi → d1 ≤ Lb.sum + (w - 1) + sb := fun d1 h1 => by clear * - h1 hhi_b; omega
    have hhc_at : ∀ d1, d1 ≤ d_hi → d1 ≤ Lc.sum + (v - 1) := fun d1 h1 => by clear * - h1 hhi_c; omega
    have h1_exact : ∀ t, 2 ≤ t → t ≤ d_hi - sb →
        gcMinK Lb w t = t / w ∧ gcMaxK Lb w t = (t - 2) / w + 1 := fun t ht2 hthi => by
      by_cases hb0 : b1 = 0
      · subst hb0
        have ht_le : t ≤ w - 1 := by simp [Lb] at hhi_b; omega
        have hbm := gcMinK_spec (L := Lb) (w := w) (t := t) (by simp [Lb]; omega)
        have hbM := gcMaxK_spec (L := Lb) (w := w) (t := t) (by omega) (by omega) (by simp [Lb]; omega)
        have h1 : gcMinK Lb w t = 0 := by
          by_contra hne; have := hbm.2.2 0 (by omega); simp [maxSum] at this; omega
        have h2 : gcMaxK Lb w t = 1 := by
          have hl : Lb.length = 1 := by simp [Lb]
          by_contra hne; have := hbM.2.2 1 (by omega) (by omega); simp [Lb, minSum] at this; omega
        rw [h1, h2, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; exact ⟨rfl, rfl⟩
      · have hk2 : 2 ≤ b1 + 1 := by omega
        have h := h3_const1_m1_exact (w := w) (k := b1 + 1) (t := t) hw3 hk2 ht2
          (by have : w * (b1 + 1) = b1 * w + w := by ring
              clear * - hhi_b hthi hLb_sum this hw3; omega)
        simpa only [Lb, Nat.add_sub_cancel] using h
    by_cases hlo_eq : gcMinK Lb w (d_lo - sb) + gcMinK Lc v d_lo = target
    · have hgb : gcMinK Lb w (d_lo - sb) ≤ gcMaxK Lb w (d_lo - sb) :=
        gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by clear * - hd_lt hhi_b; omega) hnab
      have hgc := hgc_at d_lo (by omega) (le_of_lt hd_lt)
      refine h3_const1_const1_run_at (kc := gcMinK Lc v d_lo) (rfl : Lb = _) (rfl : Lc = _)
        hw3 hv3 hwv7 le_rfl (le_of_lt hd_lt) (by omega)
        (hhb_at d_lo (le_of_lt hd_lt)) (hhc_at d_lo (le_of_lt hd_lt))
        (by clear * - hlo_eq; omega) (by clear * - hlo_eq hgb; omega)
        le_rfl (by clear * - hgc; omega) (by clear * - hlo_eq; omega)
        (fun h => by clear * - hd_lt h; omega) ?_
      intro _; rw [show target - gcMinK Lc v d_lo = gcMinK Lb w (d_lo - sb) by clear * - hlo_eq; omega]
      exact hleft_ok hlo_eq
    · by_cases hhi_eq : gcMaxK Lb w (d_hi - sb) + gcMaxK Lc v d_hi = target
      · have hgb : gcMinK Lb w (d_hi - sb) ≤ gcMaxK Lb w (d_hi - sb) :=
          gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega) (by clear * - hhi_b; omega) hnab
        have hgc := hgc_at d_hi (by omega) le_rfl
        refine h3_const1_const1_run_at (kc := gcMaxK Lc v d_hi) (rfl : Lb = _) (rfl : Lc = _)
          hw3 hv3 hwv7 (le_of_lt hd_lt) le_rfl (by omega)
          (hhb_at d_hi le_rfl) (hhc_at d_hi le_rfl)
          (by clear * - hhi_eq hgb; omega) (by clear * - hhi_eq; omega)
          (by clear * - hgc; omega) le_rfl (by clear * - hhi_eq; omega)
          ?_ (fun h => by clear * - hd_lt h; omega)
        intro _; rw [show target - gcMaxK Lc v d_hi = gcMaxK Lb w (d_hi - sb) by clear * - hhi_eq; omega]
        exact hright_ok hhi_eq
      · have hlo_lt : gcMinK Lb w (d_lo - sb) + gcMinK Lc v d_lo < target := by clear * - hlo hlo_eq; omega
        have hhi_gt : target < gcMaxK Lb w (d_hi - sb) + gcMaxK Lc v d_hi := by clear * - hhi hhi_eq; omega
        rcases exists_max_below (P := fun t => gcMinK Lb w (t - sb) + gcMinK Lc v t < target)
          (le_of_lt hd_lt) hlo_lt with ⟨d1, hd1_lo, hd1_hi, hfl_lt, hmax_d1⟩
        have hfu : target ≤ gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1 := by
          by_cases htop : d1 = d_hi
          · rw [htop]; clear * - hhi_gt; omega
          · have hge : target ≤ gcMinK Lb w (d1 + 1 - sb) + gcMinK Lc v (d1 + 1) :=
              le_of_not_gt (hmax_d1 (by clear * - hd1_hi htop; omega))
            rw [show d1 + 1 - sb = d1 - sb + 1 by clear * - hsb_lo hd1_lo; omega] at hge
            have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d1 - sb) (by omega) hble
              (by rw [hLb_hd]; omega) (by clear * - hsb_lo hd1_lo; omega)
              (by clear * - hd1_hi htop hhi_b hsb_lo hd1_lo; omega)
            have h2 := gcMinK_step_le hcp (w := v) (t := d1) (by clear * - hd1_hi htop hhi_c; omega)
            have h3 := hgc_at d1 (by clear * - hsb_lo hd1_lo; omega) hd1_hi
            clear * - hge h1 h2 h3; omega
        have hgb : gcMinK Lb w (d1 - sb) ≤ gcMaxK Lb w (d1 - sb) :=
          gcMinK_le_gcMaxK hsb hbp hble (by omega) (by clear * - hsb_lo hd1_lo; omega)
            (by clear * - hd1_hi hhi_b; omega) hnab
        have hgc := hgc_at d1 (by clear * - hsb_lo hd1_lo; omega) hd1_hi
        set kc_lo := max (gcMinK Lc v d1) (target - gcMaxK Lb w (d1 - sb))
        set kc_hi := min (gcMaxK Lc v d1) (target - gcMinK Lb w (d1 - sb))
        by_cases hd_hi : d1 = d_hi
        · by_cases hok0 : 1 + (d1 - sb - 1 - (target - kc_lo)) % (w - 1) ≥ 2 ∨ 1 + (d1 - 1 - kc_lo) % (v - 1) ≥ 2
          · exact h3_const1_const1_run_at (kc := kc_lo) (rfl : Lb = _) (rfl : Lc = _)
              hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
              (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (le_max_left _ _)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (fun _ => hok0) (fun h => by clear * - hd_hi hd_lt h; omega)
          · push Not at hok0; rcases hok0 with ⟨hok0_w, hok0_v⟩
            have hkc_lt : kc_lo < kc_hi := by
              by_contra hge
              have hkb_eq : gcMinK Lb w (d_hi - sb) = gcMaxK Lb w (d_hi - sb) := by
                dsimp only [kc_lo, kc_hi] at hge; rw [hd_hi] at hfl_lt hgb hgc hge
                clear * - hge hfl_lt hhi_gt hgb hgc; omega
              rcases h1_exact (d_hi - sb) (by omega) le_rfl with ⟨hex1, hex2⟩
              have hmod0 : (d_hi - sb) % w = 0 := by
                have hne1 := hhi_not1 rfl
                have hdiv := Nat.div_add_mod (d_hi - sb) w
                have hlt := Nat.mod_lt (d_hi - sb) (by clear * - hw3; omega : 0 < w)
                by_contra hne0
                have hsub : d_hi - sb - 2 = w * ((d_hi - sb) / w) + ((d_hi - sb) % w - 2) := by clear * - hdiv hne0 hne1; omega
                have : (d_hi - sb - 2) / w = (d_hi - sb) / w := by
                  rw [hsub, Nat.mul_add_div (by clear * - hw3; omega : 0 < w),
                    Nat.div_eq_of_lt (by clear * - hlt hne0 hne1; omega : (d_hi - sb) % w - 2 < w)]; omega
                clear * - this hex1 hex2 hkb_eq; omega
              have hkb_e : target - kc_lo = (d_hi - sb) / w := by
                dsimp only [kc_lo]; rw [hd_hi] at hfl_lt hgb hgc ⊢; clear * - hfl_lt hhi_gt hgb hgc hex1 hkb_eq; omega
              have hdiv := Nat.div_add_mod (d_hi - sb) w
              rw [hmod0, add_zero] at hdiv
              have hq_pos : 1 ≤ (d_hi - sb) / w := by
                by_contra h0; have : (d_hi - sb) / w = 0 := by omega
                rw [this, mul_zero] at hdiv; clear * - hdiv hsb_lo hd_lt; omega
              have hpos_prod : 2 ≤ (w - 1) * ((d_hi - sb) / w) :=
                le_trans (by clear * - hw3; omega : 2 ≤ (w - 1) * 1) (Nat.mul_le_mul_left (w - 1) hq_pos)
              have hwk := h3_pred_mul_add (a := w) (b := (d_hi - sb) / w) (by omega)
              have hsub : d_hi - sb - 1 - (target - kc_lo) = (w - 1) * ((d_hi - sb) / w) - 1 := by
                rw [hkb_e]; clear * - hdiv hwk hq_pos hpos_prod hsb_lo hd_lt hw3; omega
              have hmod_w : (d_hi - sb - 1 - (target - kc_lo)) % (w - 1) = w - 2 := by
                rw [hsub]; exact h3_const1_pred_mul_mod hw3 hq_pos
              rw [hd_hi] at hok0_w; clear * - hok0_w hmod_w hw3; omega
            refine h3_const1_const1_run_at (kc := kc_lo + 1) (rfl : Lb = _) (rfl : Lc = _)
              hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
              (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
              (by dsimp only [kc_lo, kc_hi] at hkc_lt ⊢; clear * - hkc_lt hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hkc_lt; omega)
              (by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega)
              (by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega)
              ?_ (fun h => by clear * - hd_hi hd_lt h; omega)
            intro _; right
            have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by clear * - hsb_lo hd1_lo; omega)
              (by clear * - hd1_hi hhi_c hv3; omega)
            have hkc1_le_M : kc_lo + 1 ≤ gcMaxK Lc v d1 := by dsimp only [kc_hi] at hkc_lt; clear * - hkc_lt; omega
            have hkc1_le : kc_lo + 1 ≤ d1 - 1 := by
              have h1 := minSum_ge_k hcp (le_trans hkc1_le_M hcM.1)
              have h2 := le_trans (Nat.add_le_add_right (minSum_mono Lc hkc1_le_M) 1) hcM.2.1
              clear * - h1 h2; omega
            have hmod0 : (d1 - 1 - kc_lo) % (v - 1) = 0 := by clear * - hok0_v; omega
            have hne := add_mod_ne_self (a := d1 - 1 - (kc_lo + 1)) (d := 1) (m := v - 1) le_rfl (by omega)
            rw [show d1 - 1 - (kc_lo + 1) + 1 = d1 - 1 - kc_lo by clear * - hkc1_le; omega, hmod0] at hne
            clear * - hne; omega
        · by_cases hd_lo : d1 = d_lo
          · subst hd_lo
            exact h3_gc_const1_const1_a1_dlo ha2 hw3 hv3 hwv7 hd_lt hsb_lo hhi_b hhi_c
              (hlo_not0 rfl) h1_exact hfl_lt hfu hhi_gt (le_of_not_gt (hmax_d1 hd_lt))
          · exact h3_const1_const1_run_at (kc := kc_lo) (rfl : Lb = _) (rfl : Lc = _)
              hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hsb_lo hd1_lo; omega)
              (hhb_at d1 hd1_hi) (hhc_at d1 hd1_hi)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (le_max_left _ _)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (by dsimp only [kc_lo]; clear * - hfl_lt hfu hgb hgc; omega)
              (fun h => absurd h hd_hi) (fun h => absurd h hd_lo)

/-- Helper: glue `(b1, b2, c1, c2, w1, w2, v1, v2)` on `const+1` vs `const+1` for Mode A (`1 ≤ h1 ≤ h - 1`). -/
private lemma h3_A0_glue_modeA {d h p q s w k m v j n h1 d1 w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (_hm1 : 1 ≤ m) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (_hn1 : 1 ≤ n)
    (hsumb : w * k + m = d) (hsumc : v * j + n = d)
    (hcard : (k + m) + (j + n) + 2 * h = p + q)
    (hh1 : 1 ≤ h1) (hh1_hi : h1 ≤ h - 1) (h2h1 : 2 * h1 + 1 ≤ p)
    (hd1l : p ≤ d1) (hd1h : d1 ≤ p + s)
    (hb_eq : ((List.replicate m 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) = b1 + b2)
    (hc_eq : ((List.replicate n 1 ++ List.replicate (j - 1) v : List ℕ) : Multiset ℕ) = c1 + c2)
    (hbc_c : b1.card + c1.card = p - 1 - 2 * h1)
    (hbs1 : w1 + b1.sum = d1) (hcs1 : v1 + c1.sum = d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hw1l : 1 ≤ w1) (hw2l : 1 ≤ w2) (hv1l : 1 ≤ v1) (hv2l : 1 ≤ v2)
    (h31 : 3 ≤ w1 + v1) (h32 : 3 ≤ w2 + v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate m 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_all : ∀ x ∈ b1 + b2, 1 ≤ x := fun x hx => by
    rw [← hb_eq] at hx; rcases sh_const1_list_mem (Multiset.mem_coe.mp hx) with rfl | rfl <;> omega
  have hc_all : ∀ y ∈ c1 + c2, 1 ≤ y := fun y hy => by
    rw [← hc_eq] at hy; rcases sh_const1_list_mem (Multiset.mem_coe.mp hy) with rfl | rfl <;> omega
  have hLb_sum := h3_const1_sum_add_w (by omega : 1 ≤ k) hsumb
  have hLc_sum := h3_const1_sum_add_w (by omega : 1 ≤ j) hsumc
  have hb2s : w2 + b2.sum = d - d1 := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hc2s : v2 + c2.sum = d - d1 := by
    have := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hbc2_c : b2.card + c2.card + 2 * (h - h1) + 1 = q := by
    have c1' := congrArg Multiset.card hb_eq; have c2' := congrArg Multiset.card hc_eq
    simp only [Multiset.coe_card, Multiset.card_add, List.length_append, List.length_replicate] at c1' c2'
    clear * - c1' c2' hbc_c hcard hh1_hi h2h1 hk2 hj2; omega
  have ht1 := hasR1Edge_universal (h := h1) (f := p) hh1 (by omega) hd1l hw1l hv1l h31
    (fun x hx => hb_all x (Multiset.mem_add.mpr (Or.inl hx)))
    (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inl hy))) hbs1 hcs1
    (by simp only [Multiset.card_cons]; omega)
  have ht2 := hasR1Edge_universal (h := h - h1) (f := q) (by omega) (by omega) (by omega) hw2l hv2l h32
    (fun x hx => hb_all x (Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inr hy))) hb2s hc2s
    (by simp only [Multiset.card_cons]; omega)
  have hLb_coe := h3_const1_coe_cons_w (w := w) (k := k) (m := m) (by omega)
  have hLc_coe := h3_const1_coe_cons_w (w := v) (k := j) (m := n) (by omega)
  exact h2_real_cast (by omega) (by rw [show (d1 - p) + (d - d1 - q) = s by omega])
    (by rw [hww, ← hb_eq, hLb_coe]) (by rw [hvv, ← hc_eq, hLc_coe]) (glue_2edge_r1 ht1 ht2)

/-- Helper: glue `(b1, b2, c1, c2, w1, w2, v1, v2)` on `const+1` vs `const+1` for Mode B2 (`h1 = h`,
    reserving one `1` from `b` on Side 2). -/
private lemma h3_A0_glue_modeB2 {d h p q s w k m v j n d1 w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hm1 : 1 ≤ m) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (_hn1 : 1 ≤ n)
    (hsumb : w * k + m = d) (hsumc : v * j + n = d)
    (hcard : (k + m) + (j + n) + 2 * h = p + q) (h2h1 : 2 * h + 1 ≤ p)
    (hd1l : p ≤ d1) (hd1h : d1 ≤ p + s)
    (hb_eq : ((List.replicate (m - 1) 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) = b1 + b2)
    (hc_eq : ((List.replicate n 1 ++ List.replicate (j - 1) v : List ℕ) : Multiset ℕ) = c1 + c2)
    (hbc_c : b1.card + c1.card = p - 1 - 2 * h)
    (hbs1 : w1 + b1.sum = d1) (hcs1 : v1 + c1.sum = d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hw1l : 1 ≤ w1) (hw2l : 1 ≤ w2) (hv1l : 1 ≤ v1) (hv2l : 1 ≤ v2)
    (h31 : 3 ≤ w1 + v1) (h32 : 3 ≤ w2 + v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate m 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_all : ∀ x ∈ b1 + b2, 1 ≤ x := fun x hx => by
    rw [← hb_eq] at hx; rcases sh_const1_list_mem (Multiset.mem_coe.mp hx) with rfl | rfl <;> omega
  have hc_all : ∀ y ∈ c1 + c2, 1 ≤ y := fun y hy => by
    rw [← hc_eq] at hy; rcases sh_const1_list_mem (Multiset.mem_coe.mp hy) with rfl | rfl <;> omega
  have hLb_sum := h3_const1_sum_add_w (by omega : 1 ≤ k) hsumb
  have hLbB_sum : (List.replicate (m - 1) 1 ++ List.replicate (k - 1) w).sum + w + 1 = d := by
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at hLb_sum ⊢; omega
  have hLc_sum := h3_const1_sum_add_w (by omega : 1 ≤ j) hsumc
  have hb2s : w2 + (1 ::ₘ b2).sum = d - d1 := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_cons] at this ⊢; omega
  have hc2s : v2 + c2.sum = d - d1 := by
    have := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hbc2_c : (1 ::ₘ b2).card + c2.card = q - 1 := by
    have c1' := congrArg Multiset.card hb_eq; have c2' := congrArg Multiset.card hc_eq
    simp only [Multiset.coe_card, Multiset.card_add, Multiset.card_cons, List.length_append, List.length_replicate] at c1' c2' ⊢
    clear * - c1' c2' hbc_c hcard h2h1 hk2 hm1 hj2 hq4; omega
  have hLbB_coe := h3_const1_coe_cons_w1 (w := w) (k := k) (m := m) (by omega) hm1
  have hLc_coe := h3_const1_coe_cons_w (w := v) (k := j) (m := n) (by omega)
  rcases sh_glue_leaf2_h (h := h) (b1 := b1) (b2 := 1 ::ₘ b2) (c1 := c1) (c2 := c2)
    (by omega) (by omega) (by omega) hpqs hd1l hd1h hw1l hw2l hv1l hv2l h31 h32
    (fun x hx => hb_all x (Multiset.mem_add.mpr (Or.inl hx)))
    (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hb_all x (Multiset.mem_add.mpr (Or.inr hx')))
    (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inl hy)))
    (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inr hy)))
    hbs1 hcs1 hb2s hc2s hww hvv (by omega) hbc2_c (Or.inl (Multiset.mem_cons_self 1 b2)) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, hfx, by rw [hfy, Multiset.add_cons, ← hb_eq, hLbB_coe], by rw [hfz, ← hc_eq, hLc_coe], hxyz, htr⟩

/-- Helper: `r2_lift_opWB` (`t = 0`, `wa = w - 2` on Side 1, `vb = v - 2` on Side 2) on `const+1` vs `const+1`. -/
private lemma h3_A0_glue_opWB {d h p q s w k m v j n h1 d1 w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (_hm1 : 1 ≤ m) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (_hn1 : 1 ≤ n)
    (hsumb : w * k + m = d) (hsumc : v * j + n = d)
    (hcard : (k + m) + (j + n) + 2 * h = p + q)
    (hh1_hi : h1 ≤ h - 1) (h2h1 : 2 * h1 + 3 ≤ p)
    (hd1l : p - 1 ≤ d1) (hd1h : d1 ≤ p - 1 + s)
    (hb_eq : ((List.replicate m 1 ++ List.replicate (k - 2) w : List ℕ) : Multiset ℕ) = b1 + b2)
    (hc_eq : ((List.replicate n 1 ++ List.replicate (j - 2) v : List ℕ) : Multiset ℕ) = c1 + c2)
    (hbc_c : b1.card + c1.card = p - 3 - 2 * h1)
    (hbs1 : w1 + (w - 2) + b1.sum = d1) (hcs1 : v1 + c1.sum = d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hw1l : 1 ≤ w1) (hw2l : 1 ≤ w2) (hv1l : 1 ≤ v1) (hv2l : 1 ≤ v2)
    (h31 : 3 ≤ w1 + v1) (h32 : 3 ≤ w2 + v2)
    (hside1 : 1 ≤ h1 ∨ (1 ∈ b1 ∨ 1 ∈ c1))
    (hside2 : 1 ≤ h - 1 - h1 ∨ (1 ∈ b2 ∨ 1 ∈ c2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate m 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_all : ∀ x ∈ b1 + b2, 1 ≤ x := fun x hx => by
    rw [← hb_eq] at hx; rcases sh_const1_list_mem (Multiset.mem_coe.mp hx) with rfl | rfl <;> omega
  have hc_all : ∀ y ∈ c1 + c2, 1 ≤ y := fun y hy => by
    rw [← hc_eq] at hy; rcases sh_const1_list_mem (Multiset.mem_coe.mp hy) with rfl | rfl <;> omega
  have hLb_sum := h3_const1_sum_add_2w hk2 hsumb
  have hLc_sum := h3_const1_sum_add_2w hj2 hsumc
  set d2 := d - 2 - d1
  have hb2s : w2 + b2.sum = d2 := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_coe, Multiset.sum_add] at this
    clear * - this hLb_sum hbs1 hww hw3 hpqs hd1h hq4; omega
  have hc2s : v2 + ((v - 2) ::ₘ c2).sum = d2 := by
    have := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_cons] at this ⊢
    clear * - this hLc_sum hcs1 hvv hv3 hpqs hd1h hq4; omega
  have hbc2_c : b2.card + c2.card + 2 * (h - 1 - h1) = q - 3 := by
    have c1' := congrArg Multiset.card hb_eq; have c2' := congrArg Multiset.card hc_eq
    simp only [Multiset.coe_card, Multiset.card_add, List.length_append, List.length_replicate] at c1' c2'
    clear * - c1' c2' hbc_c hcard hh1_hi h2h1 hk2 hj2 hh2 hq4; omega
  have ht1 : HasR1Edge d1 (p - 1) (w1 ::ₘ (w - 2) ::ₘ b1) (v1 ::ₘ c1) w1 v1 := by
    by_cases hh1_0 : h1 = 0
    · have h1_1 : 1 ∈ b1 ∨ 1 ∈ c1 := by
        rcases hside1 with hh1p | h1_1
        · clear * - hh1p hh1_0; omega
        · exact h1_1
      have hcard_e : ((w - 2) ::ₘ b1).card + c1.card + 1 = p - 1 := by
        simp only [Multiset.card_cons]; rw [hh1_0] at hbc_c; clear * - hbc_c h2h1; omega
      have hr := h2_hasR1Edge_h0_of_one (d := d1) (w := w1) (v := v1) (br := (w - 2) ::ₘ b1) (cr := c1)
        (by clear * - hcard_e hq4 hqp; omega) hw1l hv1l h31
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hw3; omega
          · exact hb_all x (Multiset.mem_add.mpr (Or.inl hx')))
        (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inl hy)))
        (by simp only [Multiset.sum_cons]; clear * - hbs1; omega) hcs1 (by clear * - hcard_e hd1l; omega)
        (by rcases h1_1 with h | h; exact Or.inl (Multiset.mem_cons_of_mem h); exact Or.inr h)
      exact hasR1Edge_cast rfl hcard_e hr
    · exact hasR1Edge_universal (h := h1) (f := p - 1) (by clear * - hh1_0; omega)
        (by clear * - hh1_0 h2h1; omega) hd1l hw1l hv1l h31
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · clear * - hw3; omega
          · exact hb_all x (Multiset.mem_add.mpr (Or.inl hx')))
        (fun y hy => hc_all y (Multiset.mem_add.mpr (Or.inl hy)))
        (by simp only [Multiset.sum_cons]; clear * - hbs1; omega) hcs1
        (by simp only [Multiset.card_cons]; clear * - hbc_c h2h1; omega)
  have ht2 : HasR1Edge d2 (q - 1) (w2 ::ₘ b2) (v2 ::ₘ (v - 2) ::ₘ c2) w2 v2 := by
    by_cases hh2_0 : h - 1 - h1 = 0
    · have h1_2 : 1 ∈ b2 ∨ 1 ∈ c2 := by
        rcases hside2 with hh2p | h1_2
        · clear * - hh2p hh2_0; omega
        · exact h1_2
      have hcard_e' : b2.card + ((v - 2) ::ₘ c2).card + 1 = q - 1 := by
        simp only [Multiset.card_cons]; rw [hh2_0] at hbc2_c; clear * - hbc2_c hq4; omega
      have hr := h2_hasR1Edge_h0_of_one (d := d2) (w := w2) (v := v2) (br := b2) (cr := (v - 2) ::ₘ c2)
        (by clear * - hcard_e' hq4; omega) hw2l hv2l h32
        (fun x hx => hb_all x (Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · clear * - hv3; omega
          · exact hc_all y (Multiset.mem_add.mpr (Or.inr hy')))
        hb2s hc2s (by clear * - hcard_e' hpqs hd1h hq4 hqp; omega)
        (by rcases h1_2 with h | h; exact Or.inl h; exact Or.inr (Multiset.mem_cons_of_mem h))
      exact hasR1Edge_cast rfl hcard_e' hr
    · exact hasR1Edge_universal (h := h - 1 - h1) (f := q - 1) (by clear * - hh2_0; omega)
        (by clear * - hq4; omega) (by clear * - hpqs hd1h hq4 hqp; omega) hw2l hv2l h32
        (fun x hx => hb_all x (Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · clear * - hv3; omega
          · exact hc_all y (Multiset.mem_add.mpr (Or.inr hy')))
        hb2s hc2s (by simp only [Multiset.card_cons]; clear * - hbc2_c hq4 hh2_0; omega)
  have hLb_coe := h3_const1_coe_cons_2w (w := w) (k := k) (m := m) hk2
  have hLc_coe := h3_const1_coe_cons_2w (w := v) (k := j) (m := n) hj2
  exact h2_real_cast (by clear * - hpqs hd1h hq4 hqp; omega)
    (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
        show (d1 - (p - 1)) + (d2 - (q - 1)) = s by clear * - hpqs hd1l hd1h hq4 hqp; omega])
    (by rw [hww, show w - 2 + 2 = w by clear * - hw3; omega, ← hb_eq, hLb_coe])
    (by rw [hvv, show v - 2 + 2 = v by clear * - hv3; omega, ← hc_eq, hLc_coe])
    (r2_lift_opWB (by clear * - hq4 hqp; omega) hd1l (by clear * - hq4; omega) (by clear * - hpqs hd1h hq4 hqp; omega) ht1 ht2)

/-- Helper: in `A0_ge2`, removing one `1` from `Lb` reduces `gcMaxK` by at most `1`. -/
private lemma h3_A0_ge2_hiB_ge {d p q s w k m : ℕ}
    (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hm2 : 2 ≤ m) (hsumb : w * k + m = d) :
    gcMaxK (List.replicate m 1 ++ List.replicate (k - 1) w) w (p + s) ≤
      gcMaxK (List.replicate (m - 1) 1 ++ List.replicate (k - 1) w) w (p + s) + 1 := by
  set L1 := List.replicate m 1 ++ List.replicate (k - 1) w
  set L2 := List.replicate (m - 1) 1 ++ List.replicate (k - 1) w
  have hL1_len : L1.length = m + (k - 1) := by simp [L1]
  have hL2_len : L2.length = (m - 1) + (k - 1) := by simp [L2]
  have hL1s : L1.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hL2s : L2.sum + 1 = L1.sum := by
    simp only [L1, L2, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hbM := gcMaxK_spec (L := L1) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hbMB := gcMaxK_spec (L := L2) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  by_cases h0 : gcMaxK L1 w (p + s) = 0
  · omega
  · by_contra hgt; push Not at hgt
    have hbM1 := hbM.1
    have hbig := hbMB.2.2 (gcMaxK L1 w (p + s) - 1) (by clear * - hbM1 hL1_len hL2_len hm2 h0; omega) (by omega)
    have hmn1 := sh_const1_list_minSum (m - 1) (k - 1) w (gcMaxK L1 w (p + s) - 1) (by clear * - hbM1 hL1_len h0; omega)
    have hmn2 := sh_const1_list_minSum m (k - 1) w (gcMaxK L1 w (p + s)) (by clear * - hbM1 hL1_len; omega)
    rw [hmn1] at hbig; have h21 := hbM.2.1; rw [hmn2] at h21
    by_cases h1 : gcMaxK L1 w (p + s) ≤ m
    · rw [if_pos (by clear * - h1 h0 hm2; omega)] at hbig
      rw [if_pos h1] at h21
      clear * - hbig h21; omega
    · rw [if_neg (by clear * - h1 h0 hm2; omega)] at hbig
      rw [if_neg h1] at h21
      rw [show gcMaxK L1 w (p + s) - 1 - (m - 1) = gcMaxK L1 w (p + s) - m by clear * - h1 h0 hm2; omega] at hbig
      clear * - hbig h21 hm2; omega

/-- Helper: in `A0_ge2`, if `gcMaxK LbB + 1 = gcMaxK Lb` and `LbB` is right-tight at `p + s`,
    then `q % w = 1` and `q ≤ w * k`. -/
private lemma h3_A0_ge2_b2_rt_forces_q1 {d p q s w k m : ℕ}
    (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hm2 : 2 ≤ m) (hsumb : w * k + m = d)
    (hkbB_e : gcMaxK (List.replicate (m - 1) 1 ++ List.replicate (k - 1) w) w (p + s) + 1 =
      gcMaxK (List.replicate m 1 ++ List.replicate (k - 1) w) w (p + s))
    (hrt_b : (p + s - 1 - gcMaxK (List.replicate (m - 1) 1 ++ List.replicate (k - 1) w) w (p + s)) % (w - 1) = 0) :
    q % w = 1 ∧ q ≤ w * k := by
  set Lb := List.replicate m 1 ++ List.replicate (k - 1) w
  set LbB := List.replicate (m - 1) 1 ++ List.replicate (k - 1) w
  have hLb_len : Lb.length = m + (k - 1) := by simp [Lb]
  have hLbB_len : LbB.length = (m - 1) + (k - 1) := by simp [LbB]
  have hLb_sum : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hLbB_sum : LbB.sum + 1 = Lb.sum := by
    simp only [Lb, LbB, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hbMB_sp := gcMaxK_spec (L := LbB) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hkbq_sp := gcMinK_spec (L := Lb) (w := w) (t := q) (by omega)
  set kbM := gcMaxK Lb w (p + s); set kbq := gcMinK Lb w q
  have hbM1 := hbM_sp.1
  have hkbM_ge_m : m ≤ kbM := by
    by_contra hlt; push Not at hlt
    have hbig := hbMB_sp.2.2 kbM (by clear * - hlt hLbB_len; omega) (by clear * - hkbB_e; omega)
    have hmnB := sh_const1_list_minSum (m - 1) (k - 1) w kbM (by clear * - hlt; omega)
    have hmnA := sh_const1_list_minSum m (k - 1) w kbM (by clear * - hlt; omega)
    rw [hmnB, if_pos (by clear * - hlt; omega)] at hbig
    have h21 := hbM_sp.2.1; rw [hmnA, if_pos (by clear * - hlt; omega)] at h21; clear * - hbig h21; omega
  have hps_eq_m : p + s = minSum Lb kbM + (w - 1) := by
    have hmnA := sh_const1_list_minSum m (k - 1) w kbM (by clear * - hbM1 hLb_len; omega)
    have hbig_opt : p + s ≤ minSum Lb kbM + (w - 1) := by
      by_cases hfull : kbM = Lb.length
      · rw [hfull]; simp [minSum]; clear * - hLb_sum hpqs hq4; omega
      · have hbig := hbMB_sp.2.2 kbM (by clear * - hbM1 hfull hLb_len hLbB_len; omega) (by clear * - hkbB_e; omega)
        have hmnB := sh_const1_list_minSum (m - 1) (k - 1) w kbM (by clear * - hbM1 hfull hLb_len; omega)
        rw [hmnB, if_neg (by clear * - hkbM_ge_m hm2; omega)] at hbig
        by_cases hm_eq : kbM = m
        · rw [hmnA, if_pos (by clear * - hm_eq; omega)]
          rw [show kbM - (m - 1) = 1 by clear * - hm_eq hm2; omega, mul_one] at hbig
          clear * - hbig hm_eq hm2 hw3; omega
        · rw [hmnA, if_neg (by clear * - hkbM_ge_m hm_eq; omega)]
          have h1 : w * (kbM - (m - 1)) = w * (kbM - m) + w := by
            rw [show kbM - (m - 1) = (kbM - m) + 1 by clear * - hkbM_ge_m hm2; omega, mul_add, mul_one]
          clear * - hbig h1 hm2 hw3; omega
    have hle_ps : minSum Lb kbM + 1 ≤ p + s := hbM_sp.2.1
    have hmn_mod := minSum_mod_of_1w hw3 (fun x hx => sh_const1_list_mem hx) hbM1
    have hkbM_le : kbM ≤ p + s := by have := minSum_ge_k hbp hbM1; clear * - this hle_ps; omega
    have hps_mod := mod_eq_of_sub_mod_zero hkbM_le
      (by rw [show p + s - kbM = p + s - 1 - gcMaxK LbB w (p + s) by clear * - hkbB_e; omega]; exact hrt_b)
    rcases dvd_sub_of_mod_eq (by clear * - hle_ps; omega : minSum Lb kbM ≤ p + s) (hmn_mod.trans hps_mod) with ⟨r, hr⟩
    have hr1 : r = 1 := by
      have hge1 : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        rw [this, mul_zero] at hr; clear * - hr hle_ps; omega
      by_contra hne
      have h2 : (w - 1) * 2 ≤ (w - 1) * r := Nat.mul_le_mul_left _ (by omega)
      clear * - h2 hr hbig_opt hw3; omega
    rw [hr1, mul_one] at hr; clear * - hr hle_ps; omega
  have hkbM_e : kbM = Lb.length - kbq := by
    dsimp only [kbM, kbq]; unfold gcMaxK; rw [show Lb.sum + w - (p + s) = q by clear * - hLb_sum hpqs; omega]
  have hkbq1 := hkbq_sp.1
  have hmx_qb : maxSum Lb kbq + 1 = q := by
    have hcomp := minSum_add_maxSum_compl Lb (k := kbM) (by rw [hkbM_e]; clear * - hkbq1; omega)
    rw [show Lb.length - kbM = kbq by clear * - hkbM_e hkbq1; omega] at hcomp
    clear * - hcomp hps_eq_m hLb_sum hpqs hw3; omega
  have hkbq_le : kbq ≤ k - 1 := by clear * - hkbM_ge_m hkbM_e hLb_len hkbq1; omega
  have hq_e : q = w * kbq + 1 := by
    have hmx := sh_const1_list_maxSum m (k - 1) w kbq (by clear * - hkbq1 hLb_len; omega)
    rw [hmx, if_pos hkbq_le] at hmx_qb; omega
  refine ⟨by rw [hq_e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)], ?_⟩
  have h1 : w * kbq ≤ w * (k - 1) := Nat.mul_le_mul_left w hkbq_le
  have h2 := h3_mul_pred_add (a := w) (b := k) (by omega)
  clear * - hq_e h1 h2 hw3; omega

/-- Helper: when `q % w = 1` and `q ≤ w * k` in `A0_ge2`, `gcMinK Lb w q = (q - 1) / w`. -/
private lemma h3_A0_ge2_gcMinK_q1 {d p q s w k m : ℕ}
    (hq4 : 4 ≤ q) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hsumb : w * k + m = d) (hqw : q % w = 1) (hq_le : q ≤ w * k) :
    gcMinK (List.replicate m 1 ++ List.replicate (k - 1) w) w q = (q - 1) / w := by
  set Lb := List.replicate m 1 ++ List.replicate (k - 1) w
  have hLb_sum : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hsp := gcMinK_spec (L := Lb) (w := w) (t := q) (by omega)
  have hdiv := Nat.div_add_mod q w; rw [hqw] at hdiv
  have hq_div : (q - 1) / w = q / w := by
    rw [show q - 1 = w * (q / w) by omega, Nat.mul_div_right _ (by omega)]
  have hmul_q : w * ((q - 1) / w) = q - 1 := by rw [hq_div]; omega
  have hq1_le : (q - 1) / w ≤ k - 1 := by
    by_contra hgt; push Not at hgt
    have h1 : w * k ≤ w * ((q - 1) / w) := Nat.mul_le_mul_left w (by omega)
    clear * - h1 hmul_q hq_le hq4; omega
  have h1 : gcMinK Lb w q ≤ (q - 1) / w := by
    by_contra hgt; push Not at hgt
    have hlt := hsp.2.2 ((q - 1) / w) hgt
    rw [sh_const1_list_maxSum m (k - 1) w ((q - 1) / w) (by omega), if_pos hq1_le] at hlt
    clear * - hlt hmul_q hw3 hq4; omega
  have h2 : (q - 1) / w ≤ gcMinK Lb w q := by
    by_contra hlt; push Not at hlt
    have hge := hsp.2.1
    rw [sh_const1_list_maxSum m (k - 1) w (gcMinK Lb w q) (by omega), if_pos (by omega)] at hge
    have hm : w * (gcMinK Lb w q + 1) ≤ w * ((q - 1) / w) := Nat.mul_le_mul_left w (by omega)
    rw [mul_add, mul_one] at hm
    clear * - hge hm hmul_q hw3; omega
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
      · subst t; rw [Nat.div_self (by omega)]
        have h1 := hsp.1; have h2 := hsp.2.1; simp [maxSum] at h1 h2
        by_contra hne; have h0 : gcMinK [1] w w = 0 := by omega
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
        have h1 := h3_pred_mul_add (a := k) (b := w) hk1
        have h2 : w * k = k * w := mul_comm w k
        omega
      have hsp_lo := gcMinK_spec (L := Lb) (w := w) (t := w * k) (by omega)
      have hsp_hi := gcMaxK_spec (L := Lb) (w := w) (t := w * k) (by omega) (by omega) (by omega)
      have hlen : Lb.length = k := by simp [Lb]; omega
      have hlo : gcMinK Lb w (w * k) = k := by
        have h1 := hsp_lo.1; rw [hlen] at h1
        by_contra hne
        have hge := hsp_lo.2.1
        rw [sh_const1_list_maxSum 1 (k - 1) w (gcMinK Lb w (w * k)) (by omega), if_pos (by omega)] at hge
        have hle1 : w * (gcMinK Lb w (w * k) + 1) ≤ w * k := Nat.mul_le_mul_left w (by omega)
        have hmul : w * (gcMinK Lb w (w * k) + 1) = w * gcMinK Lb w (w * k) + w := by ring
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

/-- Fixed-`kb` solver for constant `Lb = w^K` vs `Const+1` `Lc = 1^n ++ v^J` (no `maxGapOk` needed). -/
private lemma h3_const_vs_const1_at_k {n J K w v sb kb kc d_lo d_hi : ℕ}
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v) (_hkb : kb ≤ K) (hkc : kc ≤ n + J)
    (hlo_le_hi : max d_lo (max (sb + kb * w + 1) (minSum (List.replicate n 1 ++ List.replicate J v) kc + 1)) ≤
      min d_hi (min (sb + kb * w + w - 1) (maxSum (List.replicate n 1 ++ List.replicate J v) kc + v - 1)))
    (hnot_pt11 :
      max d_lo (max (sb + kb * w + 1) (minSum (List.replicate n 1 ++ List.replicate J v) kc + 1)) =
        min d_hi (min (sb + kb * w + w - 1) (maxSum (List.replicate n 1 ++ List.replicate J v) kc + v - 1)) →
      let d1 := max d_lo (max (sb + kb * w + 1) (minSum (List.replicate n 1 ++ List.replicate J v) kc + 1))
      ¬ (d1 = sb + kb * w + 1 ∧ (d1 - 1 - kc) % (v - 1) = 0) ∧
      ¬ (d1 = sb + kb * w + w - 1 ∧ (d1 - 1 - kc) % (v - 1) = v - 2)) :
    ∃ (d1 : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate n 1 ++ List.replicate J v : List ℕ) : Multiset ℕ) = c1 + c2 ∧
      c1.card = kc ∧ w1 + sb + kb * w = d1 ∧ v1 + c1.sum = d1 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set Lc := List.replicate n 1 ++ List.replicate J v
  set lo := max d_lo (max (sb + kb * w + 1) (minSum Lc kc + 1))
  set hi := min d_hi (min (sb + kb * w + w - 1) (maxSum Lc kc + v - 1))
  have hlo_b1 : d_lo ≤ lo := le_max_left _ _
  have hlo_b2 : sb + kb * w + 1 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlo_c : minSum Lc kc + 1 ≤ lo := le_trans (le_max_right _ _) (le_max_right _ _)
  have hhi_b1 : hi ≤ d_hi := min_le_left _ _
  have hhi_b2 : hi ≤ sb + kb * w + w - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hhi_c : hi ≤ maxSum Lc kc + v - 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have solve_at : ∀ d1, lo ≤ d1 → d1 ≤ hi →
      ¬ (d1 = sb + kb * w + 1 ∧ (d1 - 1 - kc) % (v - 1) = 0) →
      ¬ (d1 = sb + kb * w + w - 1 ∧ (d1 - 1 - kc) % (v - 1) = v - 2) →
      ∃ (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
        (Lc : Multiset ℕ) = c1 + c2 ∧ c1.card = kc ∧
        w1 + sb + kb * w = d1 ∧ v1 + c1.sum = d1 ∧
        w1 + w2 = w ∧ v1 + v2 = v ∧
        1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
        3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
    intro d1 hd1l hd1h hn11 hnww
    have hmn1 : minSum Lc kc + 1 ≤ d1 := by clear * - hlo_c hd1l; omega
    have hmx1 : d1 ≤ maxSum Lc kc + (v - 1) := by clear * - hhi_c hd1h hv3; omega
    rcases h3_const1_sub (t := d1) hv3 hkc hmn1 hmx1 with ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
    set w1 := d1 - sb - kb * w
    have hw1l : 1 ≤ w1 := by clear * - hlo_b2 hd1l; omega
    have hw1h : w1 ≤ w - 1 := by clear * - hhi_b2 hd1h hw3; omega
    have h31 : 3 ≤ w1 + v1 := by
      by_contra hlt; push Not at hlt
      exact hn11 ⟨by clear * - hw1l hv1l hlt hlo_b2 hd1l; omega, by clear * - hw1l hv1l hlt hv1e; omega⟩
    have h32 : 3 ≤ (w - w1) + (v - v1) := by
      by_contra hlt; push Not at hlt
      exact hnww ⟨by clear * - hw1l hw1h hv1l hv1h hlt hlo_b2 hd1l hw3; omega,
        by clear * - hw1l hw1h hv1l hv1h hlt hv1e hv3; omega⟩
    exact ⟨c1, c2, w1, w - w1, v1, v - v1, hc_eq, hc_c,
      by clear * - hlo_b2 hd1l; omega, hc_s,
      by clear * - hw1h hw3; omega, by clear * - hv1h hv3; omega,
      hw1l, by clear * - hw1h hw3; omega, hv1l, by clear * - hv1h hv3; omega, h31, h32⟩
  by_cases heq : lo = hi
  · rcases hnot_pt11 heq with ⟨hn11, hnww⟩
    rcases solve_at lo le_rfl hlo_le_hi hn11 hnww with ⟨c1, c2, w1, w2, v1, v2, h⟩
    exact ⟨lo, c1, c2, w1, w2, v1, v2, hlo_b1, le_trans hlo_le_hi hhi_b1, h⟩
  · have hlt : lo < hi := by clear * - hlo_le_hi heq; omega
    by_cases h11 : lo = sb + kb * w + 1 ∧ (lo - 1 - kc) % (v - 1) = 0
    · have hnww' : ¬ (lo + 1 = sb + kb * w + w - 1 ∧ (lo + 1 - 1 - kc) % (v - 1) = v - 2) := by
        rintro ⟨hb, hc⟩
        have hw3e : w = 3 := by clear * - h11 hb hw3; omega
        have hv4 : 4 ≤ v := by clear * - hwv7 hw3e; omega
        have hkc_le_mn : kc ≤ minSum Lc kc := by
          have := minSum_ge_k (L := Lc) (k := kc)
            (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega)
            (by simp [Lc]; exact hkc)
          exact this
        have hstep : lo + 1 - 1 - kc = (lo - 1 - kc) + 1 := by clear * - hlo_c hkc_le_mn; omega
        rw [hstep, Nat.add_mod, h11.2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < v - 1)] at hc
        clear * - hc hv4; omega
      rcases solve_at (lo + 1) (by omega) (by omega) (by intro h; clear * - h h11; omega) hnww' with
        ⟨c1, c2, w1, w2, v1, v2, h⟩
      exact ⟨lo + 1, c1, c2, w1, w2, v1, v2, by clear * - hlo_b1; omega, by clear * - hlt hhi_b1; omega, h⟩
    · have hnww : ¬ (lo = sb + kb * w + w - 1 ∧ (lo - 1 - kc) % (v - 1) = v - 2) := by
        rintro ⟨hb, _⟩; clear * - hb hlt hhi_b2; omega
      rcases solve_at lo le_rfl hlo_le_hi h11 hnww with ⟨c1, c2, w1, w2, v1, v2, h⟩
      exact ⟨lo, c1, c2, w1, w2, v1, v2, hlo_b1, le_trans hlo_le_hi hhi_b1, h⟩

/-- Universal no-crossing theorem for `h2_const_find_k` when `Lc[0] = 1` and `4 ≤ v`:
    produces `kb ∈ [klo, khi]` with non-empty `lo_d ≤ hi_d` interval. -/
private lemma h3_const_find_k_nocross {Lc : List ℕ} {K w v sb d_lo d_hi T : ℕ}
    (hsc : Lc.Pairwise (· ≤ ·)) (hLc_ne : Lc ≠ [])
    (hLc0 : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = 1)
    (hw3 : 3 ≤ w) (hv4 : 4 ≤ v) (hd_lt : d_lo < d_hi) (hsb_lo : sb + 1 ≤ d_lo)
    (hhi_b : d_hi ≤ sb + K * w + w - 1) (hhi_c : d_hi ≤ Lc.sum + v - 1)
    (hlo : (d_lo - sb) / w + gcMinK Lc v d_lo ≤ T)
    (hhi : T ≤ (d_hi - sb - 1) / w + gcMaxK Lc v d_hi)
    (hno_lo : T = (d_lo - sb) / w + gcMinK Lc v d_lo →
      (d_lo - sb) % w ≠ 0 ∨ d_lo < maxSum Lc (gcMinK Lc v d_lo) + (v - 1))
    (hno_hi : T = (d_hi - sb - 1) / w + gcMaxK Lc v d_hi →
      (d_hi - sb) % w ≠ 0 ∨ minSum Lc (gcMaxK Lc v d_hi) + 1 < d_hi) :
    ∃ kb, kb ≤ K ∧ kb ≤ T ∧ T - kb ≤ Lc.length ∧
      max d_lo (max (sb + kb * w + 1) (minSum Lc (T - kb) + 1)) ≤
        min d_hi (min (sb + kb * w + w - 1) (maxSum Lc (T - kb) + v - 1)) := by
  have hcm := gcMinK_spec (L := Lc) (w := v) (t := d_lo) (by omega)
  have hcM := gcMaxK_spec (L := Lc) (w := v) (t := d_hi) (by omega) (by omega) (by omega)
  have hdiv_K : ∀ t, t ≤ K * w + w - 1 → t / w ≤ K := by
    intro t ht
    have h1 := Nat.mul_div_le t w
    by_contra hgt; push Not at hgt
    have h2 : w * (K + 1) ≤ w * (t / w) := Nat.mul_le_mul_left w (by omega)
    have h3 : w * (K + 1) = K * w + w := by ring
    clear * - h1 h2 h3 ht hw3; omega
  have hhi_div_K : (d_hi - sb - 1) / w ≤ K := hdiv_K (d_hi - sb - 1) (by omega)
  set klo := T - Lc.length
  set khi := min K T
  have hklo_le_khi : klo ≤ khi := by
    have hhi_le : T ≤ K + Lc.length := by have := hcM.1; omega
    omega
  have hok_u_lo : max d_lo (sb + klo * w + 1) ≤ min d_hi (maxSum Lc (T - klo) + v - 1) := by
    by_cases hT : T ≤ Lc.length
    · have hklo0 : klo = 0 := by omega
      rw [hklo0, zero_mul, add_zero, Nat.sub_zero]
      have hmx : maxSum Lc (gcMinK Lc v d_lo) ≤ maxSum Lc T :=
        maxSum_mono Lc (Nat.le_trans (Nat.le_add_left _ _) hlo)
      omega
    · have hTk : T - klo = Lc.length := by omega
      have hmx_len : maxSum Lc Lc.length = Lc.sum := by unfold maxSum; simp
      rw [hTk, hmx_len]
      have hkb_le : klo ≤ (d_hi - sb - 1) / w := by have := hcM.1; omega
      have hdiv := Nat.mul_div_le (d_hi - sb - 1) w
      have hm : klo * w ≤ w * ((d_hi - sb - 1) / w) := by
        have := Nat.mul_le_mul_left w hkb_le; rw [mul_comm w klo] at this; exact this
      omega
  have hok_l_hi : max d_lo (minSum Lc (T - khi) + 1) ≤ min d_hi (sb + khi * w + w - 1) := by
    by_cases hKT : K ≤ T
    · have hkh : khi = K := min_eq_left hKT
      rw [hkh]
      have hkc_le : T - K ≤ gcMaxK Lc v d_hi := by omega
      have hmn := minSum_mono Lc hkc_le
      omega
    · have hkh : khi = T := min_eq_right (by omega)
      rw [hkh, Nat.sub_self]
      have hmn0 : minSum Lc 0 = 0 := by simp [minSum]
      rw [hmn0]
      have hdiv := Nat.div_add_mod (d_lo - sb) w
      have hmod := Nat.mod_lt (d_lo - sb) (by omega : 0 < w)
      have h1 : (d_lo - sb) / w ≤ T := by omega
      have hm : w * ((d_lo - sb) / w) ≤ T * w := by
        have := Nat.mul_le_mul_left w h1; rw [mul_comm w T] at this; exact this
      omega
  rcases h2_const_find_k (a := w) (w := w) (v := v) (sb := sb) (sc := 0) (target := T)
      (d2_lo := d_lo) (d2_hi := d_hi)
      hsc (by omega) (by omega) hklo_le_khi (min_le_right K T) (by omega) (le_of_lt hd_lt)
      (by simp only [zero_add]; exact hok_u_lo) (by simp only [zero_add]; exact hok_l_hi) with
    ⟨kb, hkb_lo, hkb_hi, hoku, hok | ⟨hkb_lt, hbad1, hbad2⟩⟩
  · refine ⟨kb, le_trans hkb_hi (min_le_left K T), le_trans hkb_hi (min_le_right K T), by clear * - hkb_lo; omega, ?_⟩
    simp only [zero_add] at hok; exact hok
  · exfalso
    simp only [zero_add] at hbad1 hbad2 hoku
    set kc := T - kb
    have hkb_ltT : kb < T := lt_of_lt_of_le hkb_lt (min_le_right K T)
    have hkc1 : 1 ≤ kc := by clear * - hkb_ltT; omega
    have hkc_le : kc ≤ Lc.length := by clear * - hkb_lo; omega
    clear hkb_hi hkb_lo hkb_lt hoku klo khi hklo_le_khi hok_u_lo hok_l_hi hdiv_K hhi_div_K
    have hhead := h2_minSum_le_maxSum_pred_add_head hsc hkc1 hkc_le
    rw [hLc0] at hhead
    have hAB : minSum Lc kc + 1 + 1 ≤ maxSum Lc (kc - 1) + v - 1 := by omega
    set M := sb + (kb + 1) * w
    have hM_eq1 : sb + kb * w + w - 1 = M - 1 := by
      have : (kb + 1) * w = kb * w + w := by ring
      omega
    have hM_eq2 : sb + (kb + 1) * w + 1 = M + 1 := rfl
    rw [hM_eq2, show T - (kb + 1) = kc - 1 by omega] at hbad1
    rw [hM_eq1] at hbad2
    by_cases hM_lo : M ≤ d_lo
    · have hdiv_lo : kb + 1 ≤ (d_lo - sb) / w := by
        have hdm := Nat.div_add_mod (d_lo - sb) w
        have hml := Nat.mod_lt (d_lo - sb) (by omega : 0 < w)
        by_contra hgt; push Not at hgt
        have h1 : w * ((d_lo - sb) / w + 1) ≤ w * (kb + 1) := Nat.mul_le_mul_left w (by omega)
        have h2 : w * ((d_lo - sb) / w + 1) = w * ((d_lo - sb) / w) + w := by ring
        have h3 : (kb + 1) * w = w * (kb + 1) := mul_comm _ _
        clear * - hdm hml h1 h2 h3 hM_lo hsb_lo; omega
      by_cases hM_lt : M < d_lo
      · have hB_lt : maxSum Lc (kc - 1) + v - 1 < d_lo := by omega
        have hkc_le_cm : kc ≤ gcMinK Lc v d_lo := by
          by_contra hgt; push Not at hgt
          have := maxSum_mono Lc (show gcMinK Lc v d_lo ≤ kc - 1 by omega)
          omega
        omega
      · have hM_e : M = d_lo := by omega
        have hds_e : d_lo - sb = w * (kb + 1) := by
          have : (kb + 1) * w = w * (kb + 1) := mul_comm _ _
          clear * - hM_e hsb_lo this; omega
        have hmod0 : (d_lo - sb) % w = 0 := by rw [hds_e, Nat.mul_mod_right]
        have hdiv_e : (d_lo - sb) / w = kb + 1 := by rw [hds_e, Nat.mul_div_right _ (by omega)]
        have hB_le : maxSum Lc (kc - 1) + v - 1 ≤ d_lo := by omega
        by_cases hkc_gt : gcMinK Lc v d_lo < kc - 1
        · have hpos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
            rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
            have := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
            omega
          have hstep_mx : maxSum Lc (gcMinK Lc v d_lo) + 1 ≤ maxSum Lc (kc - 1) := by
            have h1 := maxSum_succ_ge_add_one hpos (show gcMinK Lc v d_lo < Lc.length by omega)
            exact le_trans h1 (maxSum_mono Lc (by omega))
          omega
        · by_cases hkc_eq : gcMinK Lc v d_lo = kc - 1
          · have hT_eq : T = (d_lo - sb) / w + gcMinK Lc v d_lo := by omega
            rcases hno_lo hT_eq with hne | hlt
            · exact hne hmod0
            · rw [hkc_eq] at hlt; omega
          · omega
    · by_cases hM_hi : d_hi ≤ M
      · have hdiv_hi : (d_hi - sb - 1) / w ≤ kb := by
          have h1 := Nat.mul_div_le (d_hi - sb - 1) w
          by_contra hgt; push Not at hgt
          have h2 : w * (kb + 1) ≤ w * ((d_hi - sb - 1) / w) := Nat.mul_le_mul_left w (by omega)
          have h3 : (kb + 1) * w = w * (kb + 1) := mul_comm _ _
          clear * - h1 h2 h3 hM_hi hsb_lo hd_lt; omega
        by_cases hM_gt : d_hi < M
        · have hA_gt : d_hi < minSum Lc kc + 1 := by omega
          have hkc_gt_M : gcMaxK Lc v d_hi < kc := by
            by_contra hle; push Not at hle
            have := minSum_mono Lc hle; omega
          omega
        · have hM_e : d_hi = M := by omega
          have hds_e : d_hi - sb = w * (kb + 1) := by
            have : (kb + 1) * w = w * (kb + 1) := mul_comm _ _
            clear * - hM_e hsb_lo hd_lt this; omega
          have hmod0 : (d_hi - sb) % w = 0 := by rw [hds_e, Nat.mul_mod_right]
          have hdiv_e : (d_hi - sb - 1) / w = kb := by
            have hmul : w * (kb + 1) = w * kb + w := by ring
            have hsub : d_hi - sb - 1 = w * kb + (w - 1) := by clear * - hds_e hmul hw3; omega
            have h0 : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
            rw [hsub, Nat.mul_add_div (by omega), h0]; omega
          have hA_ge : d_hi ≤ minSum Lc kc + 1 := by omega
          by_cases hkc_eq : kc = gcMaxK Lc v d_hi
          · have hT_eq : T = (d_hi - sb - 1) / w + gcMaxK Lc v d_hi := by omega
            rcases hno_hi hT_eq with hne | hlt
            · exact hne hmod0
            · rw [← hkc_eq] at hlt; omega
          · have hkc_gt_M : gcMaxK Lc v d_hi < kc := by
              by_contra hle; push Not at hle
              have hpos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
                rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
                have := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi
                omega
              have hstep_mn : minSum Lc kc + 1 ≤ minSum Lc (gcMaxK Lc v d_hi) := by
                have h1 : minSum Lc kc + 1 ≤ minSum Lc (kc + 1) := by
                  unfold minSum
                  rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
                  have := hpos (Lc[kc]'(by omega)) (List.getElem_mem _); omega
                exact le_trans h1 (minSum_mono Lc (by omega))
              omega
            omega
      · omega

/-- Endpoint characterization of `(t - 1 - x) % (m - 1)` for `m = 1` (`1^1 ++ m^b`). -/
private lemma h3_const1_m1_v1_end {m t x : ℕ}
    (hm3 : 3 ≤ m) (ht2 : 2 ≤ t) (hx_lo : t / m ≤ x) (hx_hi : x ≤ (t - 2) / m + 1) :
    ((t - 1 - x) % (m - 1) = 0 → x = (t - 2) / m + 1 ∧ (t % m = 1 ∨ t % m = 2)) ∧
    ((t - 1 - x) % (m - 1) = m - 2 → x = t / m ∧ (t % m = 0 ∨ t % m = m - 1)) := by
  have hdiv := Nat.div_add_mod t m
  have hmod := Nat.mod_lt t (by omega : 0 < m)
  set q := t / m; set r := t % m
  have hsub_t : t = m * q + r := by omega
  have hmq := h3_pred_mul_add (a := m) (b := q) (by omega)
  have hmq_c : (m - 1) * q + q = m * q := hmq
  by_cases hr0 : r = 0
  · have hq1 : 1 ≤ q := by
      by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, hr0, mul_zero, add_zero] at hsub_t; omega
    have hmulq := h3_mul_pred_add (a := m) (b := q) hq1
    have hmulq1 := h3_mul_pred_add (a := m - 1) (b := q) hq1
    have hu2 : (t - 2) / m + 1 = q := by
      have h1 : t - 2 = m * (q - 1) + (m - 2) := by clear * - hsub_t hr0 hmulq hm3; omega
      have h0 : (m - 2) / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, Nat.mul_add_div (by omega), h0]; omega
    have hxe : x = q := by omega
    have hrem : (t - 1 - x) % (m - 1) = m - 2 := by
      have h1 : t - 1 - x = (m - 1) * (q - 1) + (m - 2) := by
        clear * - hsub_t hr0 hxe hmq_c hmulq1 hm3 hq1; omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hrem]; exact ⟨fun h => by omega, fun _ => ⟨hxe, Or.inl hr0⟩⟩
  · by_cases hr1 : r = 1
    · have hq1 : 1 ≤ q := by
        by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, hr1, mul_zero, zero_add] at hsub_t; omega
      have hmulq := h3_mul_pred_add (a := m) (b := q) hq1
      have hu2 : (t - 2) / m + 1 = q := by
        have h1 : t - 2 = m * (q - 1) + (m - 1) := by clear * - hsub_t hr1 hmulq hm3; omega
        have h0 : (m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, Nat.mul_add_div (by omega), h0]; omega
      have hxe : x = q := by omega
      have hrem : (t - 1 - x) % (m - 1) = 0 := by
        have h1 : t - 1 - x = (m - 1) * q := by clear * - hsub_t hr1 hxe hmq_c hm3; omega
        rw [h1, Nat.mul_mod_right]
      rw [hrem]; exact ⟨fun _ => ⟨by omega, Or.inl hr1⟩, fun h => by omega⟩
    · have hr2 : 2 ≤ r := by omega
      have hu2 : (t - 2) / m + 1 = q + 1 := by
        have h1 : t - 2 = m * q + (r - 2) := by clear * - hsub_t hr2; omega
        have h0 : (r - 2) / m = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, Nat.mul_add_div (by omega), h0, add_zero]
      by_cases hxq : x = q
      · have hrem : (t - 1 - x) % (m - 1) = r - 1 := by
          have h1 : t - 1 - x = (m - 1) * q + (r - 1) := by clear * - hsub_t hxq hmq_c hr2; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hrem]; exact ⟨fun h => by omega, fun h => ⟨hxq, Or.inr (by omega)⟩⟩
      · have hxq1 : x = q + 1 := by omega
        have hrem : (t - 1 - x) % (m - 1) = r - 2 := by
          have h1 : t - 1 - x = (m - 1) * q + (r - 2) := by clear * - hsub_t hxq1 hmq_c hr2; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hrem]; exact ⟨fun h => ⟨by omega, Or.inr (by omega)⟩, fun h => by omega⟩

/-- Universal `m = 1, n = 1` shifted Const+1 vs Const+1 solver (`h3_gc_const1_const1_11`).
    Valid up to `d_hi - sb ≤ w * (b1 + 1)` and `d_hi ≤ v * (b2 + 1)`, with zero modulo locks
    in the strict interior `lo(d_lo) < target < hi(d_hi)`. -/
private lemma h3_gc_const1_const1_11 {b1 b2 w v d_lo d_hi sb target : ℕ}
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lt : d_lo < d_hi) (hsb_lo : sb + 2 ≤ d_lo)
    (hhi_b : d_hi - sb ≤ w * (b1 + 1)) (hhi_c : d_hi ≤ v * (b2 + 1))
    (hlo : (d_lo - sb) / w + d_lo / v ≤ target)
    (hhi : target ≤ (d_hi - sb - 2) / w + 1 + ((d_hi - 2) / v + 1))
    (hleft_ok : (d_lo - sb) / w + d_lo / v = target →
      ((d_lo - sb) % w ≠ 0 ∧ (d_lo - sb) % w ≠ w - 1) ∨
      (d_lo % v ≠ 0 ∧ d_lo % v ≠ v - 1) ∨
      (d_lo + 1 - sb) / w + (d_lo + 1) / v ≤ target)
    (hright_ok : (d_hi - sb - 2) / w + 1 + ((d_hi - 2) / v + 1) = target →
      ((d_hi - sb) % w ≠ 1 ∧ (d_hi - sb) % w ≠ 2) ∨
      (d_hi % v ≠ 1 ∧ d_hi % v ≠ 2) ∨
      (d_lo + 1 < d_hi ∧ target ≤ (d_hi - 1 - sb - 2) / w + 1 + ((d_hi - 1 - 2) / v + 1))) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate 1 1 ++ List.replicate b1 w : List ℕ) : Multiset ℕ) = b₁ + b₂ ∧
      ((List.replicate 1 1 ++ List.replicate b2 v : List ℕ) : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  set Lb := List.replicate 1 1 ++ List.replicate b1 w
  set Lc := List.replicate 1 1 ++ List.replicate b2 v
  have hLb_sum : Lb.sum + (w - 1) = w * (b1 + 1) := by
    simp only [Lb, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    have : w * (b1 + 1) = b1 * w + w := by ring
    omega
  have hLc_sum : Lc.sum + (v - 1) = v * (b2 + 1) := by
    simp only [Lc, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    have : v * (b2 + 1) = b2 * v + v := by ring
    omega
  have hstep_div : ∀ t m, 3 ≤ m → 2 ≤ t → (t + 1) / m ≤ (t - 2) / m + 1 := by
    intro t m hm3 ht2
    have h1 : t + 1 ≤ t - 2 + m := by omega
    calc (t + 1) / m ≤ (t - 2 + m) / m := Nat.div_le_div_right h1
      _ = (t - 2) / m + 1 := Nat.add_div_right (t - 2) (by omega)
  have solve_at_d1 : ∀ d1, d_lo ≤ d1 → d1 ≤ d_hi →
      (d1 - sb) / w + d1 / v ≤ target →
      target ≤ (d1 - sb - 2) / w + 1 + ((d1 - 2) / v + 1) →
      (d1 = d_hi → target = (d_hi - sb - 2) / w + 1 + ((d_hi - 2) / v + 1) →
        ((d_hi - sb) % w ≠ 1 ∧ (d_hi - sb) % w ≠ 2) ∨ (d_hi % v ≠ 1 ∧ d_hi % v ≠ 2)) →
      (d1 = d_lo → (d_lo - sb) / w + d_lo / v = target →
        ((d_lo - sb) % w ≠ 0 ∧ (d_lo - sb) % w ≠ w - 1) ∨ (d_lo % v ≠ 0 ∧ d_lo % v ≠ v - 1)) →
      ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
        d_lo ≤ d1' ∧ d1' ≤ d_hi ∧
        (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
        b₁.card + c₁.card = target ∧
        w₁ + sb + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
        w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
        1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
        3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
    intro d1 hd1l hd1h hlo1 hhi1 hr_at hl_at
    set u1 := (d1 - sb) / w; set u2 := (d1 - sb - 2) / w + 1
    set x1 := d1 / v; set x2 := (d1 - 2) / v + 1
    have hu12 : u1 ≤ u2 := by
      have h1 : d1 - sb ≤ d1 - sb - 2 + w := by clear * - hw3 hsb_lo hd1l; omega
      calc (d1 - sb) / w ≤ (d1 - sb - 2 + w) / w := Nat.div_le_div_right h1
        _ = (d1 - sb - 2) / w + 1 := Nat.add_div_right _ (by omega)
    have hx12 : x1 ≤ x2 := by
      have h1 : d1 ≤ d1 - 2 + v := by clear * - hv3 hsb_lo hd1l; omega
      calc d1 / v ≤ (d1 - 2 + v) / v := Nat.div_le_div_right h1
        _ = (d1 - 2) / v + 1 := Nat.add_div_right _ (by omega)
    have hex_b := h3_const1_m1_exact_le (k := b1 + 1) hw3 (by omega)
      (by clear * - hsb_lo hd1l; omega : 2 ≤ d1 - sb) (by clear * - hhi_b hd1h hsb_lo hd1l; omega)
    have hex_c := h3_const1_m1_exact_le (k := b2 + 1) hv3 (by omega)
      (by clear * - hsb_lo hd1l; omega : 2 ≤ d1) (by clear * - hhi_c hd1h; omega)
    simp only [Nat.add_sub_cancel] at hex_b hex_c
    have hsp_bm := gcMinK_spec (L := Lb) (w := w) (t := d1 - sb) (by clear * - hLb_sum hhi_b hd1h hsb_lo hd1l; omega)
    have hsp_bM := gcMaxK_spec (L := Lb) (w := w) (t := d1 - sb) (by omega) (by omega)
      (by clear * - hLb_sum hhi_b hd1h hsb_lo hd1l hw3; omega)
    have hsp_cm := gcMinK_spec (L := Lc) (w := v) (t := d1) (by clear * - hLc_sum hhi_c hd1h; omega)
    have hsp_cM := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by omega) (by omega)
      (by clear * - hLc_sum hhi_c hd1h hv3; omega)
    set kb := min u2 (target - x1); set kc := target - kb
    have hkb_lo : u1 ≤ kb := by dsimp only [kb]; clear * - hlo1 hhi1 hu12; omega
    have hkb_hi : kb ≤ u2 := min_le_left _ _
    have hx1_t : x1 ≤ target := Nat.le_trans (Nat.le_add_left _ _) hlo1
    have hkb_le_t : kb ≤ target := le_trans (min_le_right _ _) (Nat.sub_le _ _)
    have hkb_kc : kb + kc = target := Nat.add_sub_cancel' hkb_le_t
    have hkc_lo : x1 ≤ kc := by
      have h1 : kb ≤ target - x1 := min_le_right _ _
      clear * - h1 hx1_t hkb_kc; omega
    have hkc_hi : kc ≤ x2 := by
      rcases min_choice u2 (target - x1) with h | h
      · have hkb_e : kb = u2 := h
        exact Nat.sub_le_of_le_add (by rw [hkb_e, add_comm]; exact hhi1)
      · have hkb_e : kb = target - x1 := h
        have hkc_e : kc = x1 := by dsimp only [kc]; rw [hkb_e]; exact Nat.sub_sub_self hx1_t
        rw [hkc_e]; exact hx12
    have hkb_le : kb ≤ 1 + b1 := by
      have h1 := hsp_bM.1; rw [hex_b.2] at h1
      simp only [Lb, List.length_append, List.length_replicate] at h1
      exact le_trans hkb_hi h1
    have hkc_le : kc ≤ 1 + b2 := by
      have h1 := hsp_cM.1; rw [hex_c.2] at h1
      simp only [Lc, List.length_append, List.length_replicate] at h1
      exact le_trans hkc_hi h1
    have hb_mn : minSum Lb kb + 1 ≤ d1 - sb :=
      le_trans (Nat.add_le_add_right (minSum_mono Lb (by rw [hex_b.2]; exact hkb_hi)) 1) hsp_bM.2.1
    have hb_mx : d1 - sb ≤ maxSum Lb kb + (w - 1) :=
      le_trans hsp_bm.2.1 (Nat.add_le_add_right (maxSum_mono Lb (by rw [hex_b.1]; exact hkb_lo)) (w - 1))
    have hc_mn : minSum Lc kc + 1 ≤ d1 :=
      le_trans (Nat.add_le_add_right (minSum_mono Lc (by rw [hex_c.2]; exact hkc_hi)) 1) hsp_cM.2.1
    have hc_mx : d1 ≤ maxSum Lc kc + (v - 1) :=
      le_trans hsp_cm.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by rw [hex_c.1]; exact hkc_lo)) (v - 1))
    rcases h3_const1_sub (t := d1 - sb) hw3 hkb_le hb_mn hb_mx with ⟨b₁, b₂, w₁, hb_eq, hb_c, hb_s, hw1l, hw1h, hw1e⟩
    rcases h3_const1_sub (t := d1) hv3 hkc_le hc_mn hc_mx with ⟨c₁, c₂, v₁, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
    have hup : w₁ = 1 ∧ v₁ = 1 → d1 < d_hi := by
      rintro ⟨hw1_1, hv1_1⟩
      by_contra hge; have hde : d1 = d_hi := by clear * - hge hd1h; omega
      have hbw := (h3_const1_m1_v1_end hw3 (by clear * - hsb_lo hd1l; omega) hkb_lo hkb_hi).1 (by clear * - hw1_1 hw1e; omega)
      have hcv := (h3_const1_m1_v1_end hv3 (by clear * - hsb_lo hd1l; omega) hkc_lo hkc_hi).1 (by clear * - hv1_1 hv1e; omega)
      have hTeq : target = (d_hi - sb - 2) / w + 1 + ((d_hi - 2) / v + 1) := by
        subst hde; clear * - hbw hcv hkb_kc; omega
      rcases hr_at hde hTeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst hde; rcases hbw.2 with h | h <;> omega
      · subst hde; rcases hcv.2 with h | h <;> omega
    have hdn : w₁ = w - 1 ∧ v₁ = v - 1 → d_lo < d1 := by
      rintro ⟨hw1_m, hv1_m⟩
      by_contra hle; have hde : d1 = d_lo := by clear * - hle hd1l; omega
      have hbw := (h3_const1_m1_v1_end hw3 (by clear * - hsb_lo hd1l; omega) hkb_lo hkb_hi).2 (by clear * - hw1_m hw1e hw3; omega)
      have hcv := (h3_const1_m1_v1_end hv3 (by clear * - hsb_lo hd1l; omega) hkc_lo hkc_hi).2 (by clear * - hv1_m hv1e hv3; omega)
      have hTeq : (d_lo - sb) / w + d_lo / v = target := by
        subst hde; clear * - hbw hcv hkb_kc; omega
      rcases hl_at hde hTeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst hde; rcases hbw.2 with h | h <;> omega
      · subst hde; rcases hcv.2 with h | h <;> omega
    rcases sh_shift_step (p := d_lo) (s := d_hi - d_lo) hw3 hv3 hwv7 hd1l (by omega) hw1l hw1h hv1l hv1h
      (show w₁ + (sb + b₁.sum) = d1 by clear * - hb_s hsb_lo hd1l; omega) hc_s
      (fun h => by have := hup h; omega) hdn with
      ⟨d1', w1', w2', v1', v2', hd1l', hd1h', hsb', hsc', hww, hvv, hw1l', hw2l', hv1l', hv2l', h31, h32⟩
    exact ⟨d1', b₁, b₂, c₁, c₂, w1', w2', v1', v2', hd1l', by clear * - hd1h' hd_lt; omega, hb_eq, hc_eq,
      by clear * - hb_c hc_c hkb_kc; omega,
      by clear * - hsb'; omega, hsc', hww, hvv, hw1l', hw2l', hv1l', hv2l', h31, h32⟩
  rcases exists_max_below (P := fun d1 => (d1 - sb) / w + d1 / v ≤ target) (le_of_lt hd_lt) hlo with
    ⟨d1, hd1l, hd1h, hlo1, hmax1⟩
  have hhi1 : target ≤ (d1 - sb - 2) / w + 1 + ((d1 - 2) / v + 1) := by
    by_cases hlt : d1 < d_hi
    · have hgt : target < (d1 + 1 - sb) / w + (d1 + 1) / v := by have := hmax1 hlt; omega
      have h1 := hstep_div (d1 - sb) w hw3 (by omega)
      have h2 := hstep_div d1 v hv3 (by omega)
      rw [show d1 - sb + 1 = d1 + 1 - sb by omega] at h1; omega
    · have : d1 = d_hi := by omega
      subst this; exact hhi
  by_cases hrt_alt : d1 = d_hi ∧ target = (d_hi - sb - 2) / w + 1 + ((d_hi - 2) / v + 1) ∧
      ((d_hi - sb) % w = 1 ∨ (d_hi - sb) % w = 2) ∧ (d_hi % v = 1 ∨ d_hi % v = 2)
  · rcases hrt_alt with ⟨hd1e, hTeq, hbw, hcv⟩
    have hhi_prev : d_lo + 1 < d_hi ∧ target ≤ (d_hi - 1 - sb - 2) / w + 1 + ((d_hi - 1 - 2) / v + 1) := by
      rcases hright_ok hTeq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · exfalso; rcases hbw with h | h <;> omega
      · exfalso; rcases hcv with h | h <;> omega
      · exact h
    have hlo_prev : (d_hi - 1 - sb) / w + (d_hi - 1) / v ≤ target :=
      le_trans (Nat.add_le_add (Nat.div_le_div_right (by omega : d_hi - 1 - sb ≤ d_hi - sb))
          (Nat.div_le_div_right (by omega : d_hi - 1 ≤ d_hi)))
        (by rw [← hd1e]; exact hlo1)
    exact solve_at_d1 (d_hi - 1) (by omega) (by omega) hlo_prev hhi_prev.2 (fun h => by omega) (fun h => by omega)
  · refine solve_at_d1 d1 hd1l hd1h hlo1 hhi1 (fun hde hTeq => ?_) (fun hde hTeq => ?_)
    · by_contra hno; push Not at hno
      exact hrt_alt ⟨hde, hTeq, by omega, by omega⟩
    · rcases hleft_ok hTeq with h | h | hlo_succ
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have := hmax1 (by omega : d1 < d_hi); rw [hde] at this; exact this hlo_succ

/-- Combined `h3_const_find_k_nocross` + `h3_const_vs_const1_at_k` solver for constant `w^K` vs
    `Const+1` `1^n ++ v^J` (`1 ≤ n`, `4 ≤ v`). Automatically shifts past interior `lo = hi` point traps! -/
private lemma h3_const_vs_const1_solve {n J K w v sb d_lo d_hi T : ℕ}
    (hn1 : 1 ≤ n) (hw3 : 3 ≤ w) (hv4 : 4 ≤ v) (hd_lt : d_lo < d_hi) (hsb_lo : sb + 1 ≤ d_lo)
    (hhi_b : d_hi ≤ sb + K * w + w - 1) (hhi_c : d_hi ≤ (List.replicate n 1 ++ List.replicate J v).sum + v - 1)
    (hlo : (d_lo - sb) / w + gcMinK (List.replicate n 1 ++ List.replicate J v) v d_lo ≤ T)
    (hhi : T ≤ (d_hi - sb - 1) / w + gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_hi)
    (hno_lo : T = (d_lo - sb) / w + gcMinK (List.replicate n 1 ++ List.replicate J v) v d_lo →
      (d_lo - sb) % w ≠ 0 ∨
      d_lo < maxSum (List.replicate n 1 ++ List.replicate J v) (gcMinK (List.replicate n 1 ++ List.replicate J v) v d_lo) + (v - 1))
    (hno_hi : T = (d_hi - sb - 1) / w + gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_hi →
      (d_hi - sb) % w ≠ 0 ∨
      minSum (List.replicate n 1 ++ List.replicate J v) (gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_hi) + 1 < d_hi)
    (hno_pt_lo : (d_hi = d_lo + 1 ∨ T = (d_lo - sb) / w + gcMinK (List.replicate n 1 ++ List.replicate J v) v d_lo) →
      (d_lo - sb) % w = w - 1 →
      gcMinK (List.replicate n 1 ++ List.replicate J v) v d_lo ≤ T - (d_lo - sb) / w →
      T - (d_lo - sb) / w ≤ gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_lo →
      (d_lo - 1 - (T - (d_lo - sb) / w)) % (v - 1) ≠ v - 2)
    (hno_pt_hi : (d_hi = d_lo + 1 ∨ T = (d_hi - sb - 1) / w + gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_hi) →
      (d_hi - sb) % w = 1 →
      gcMinK (List.replicate n 1 ++ List.replicate J v) v d_hi ≤ T - (d_hi - sb - 1) / w →
      T - (d_hi - sb - 1) / w ≤ gcMaxK (List.replicate n 1 ++ List.replicate J v) v d_hi →
      (d_hi - 1 - (T - (d_hi - sb - 1) / w)) % (v - 1) ≠ 0) :
    ∃ (d1 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
      ((List.replicate 0 1 ++ List.replicate K w : List ℕ) : Multiset ℕ) = b1 + b2 ∧
      ((List.replicate n 1 ++ List.replicate J v : List ℕ) : Multiset ℕ) = c1 + c2 ∧
      b1.card + c1.card = T ∧
      w1 + sb + b1.sum = d1 ∧ v1 + c1.sum = d1 ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set Lc := List.replicate n 1 ++ List.replicate J v
  have hsc := sh_const1_list_pairwise n J v (by omega)
  have hLc_ne : Lc ≠ [] := by simp [Lc]; omega
  have hLc0 : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) = 1 := by
    have : 0 < (List.replicate n 1).length := by simp; omega
    simp [Lc, List.getElem_append_left this]
  have hLc_mem : ∀ y ∈ Lc, y = 1 ∨ y = v := fun y hy => sh_const1_list_mem hy
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rcases hLc_mem y hy with rfl | rfl <;> omega
  rcases h3_const_find_k_nocross hsc hLc_ne hLc0 hw3 hv4 hd_lt hsb_lo hhi_b hhi_c hlo hhi hno_lo hno_hi with
    ⟨kb, hkbK, hkbT, hkcL, hlo_hi⟩
  set kc := T - kb
  have hkc_le : kc ≤ n + J := by simp only [List.length_append, List.length_replicate] at hkcL; exact hkcL
  have pack : ∀ (d1 kb' : ℕ) (c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d_lo ≤ d1 → d1 ≤ d_hi → kb' ≤ K → (Lc : Multiset ℕ) = c1 + c2 →
      kb' + c1.card = T → w1 + sb + kb' * w = d1 → v1 + c1.sum = d1 →
      w1 + w2 = w → v1 + v2 = v →
      1 ≤ w1 → 1 ≤ w2 → 1 ≤ v1 → 1 ≤ v2 → 3 ≤ w1 + v1 → 3 ≤ w2 + v2 →
      ∃ (d1 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
        d_lo ≤ d1 ∧ d1 ≤ d_hi ∧
        ((List.replicate 0 1 ++ List.replicate K w : List ℕ) : Multiset ℕ) = b1 + b2 ∧
        (Lc : Multiset ℕ) = c1 + c2 ∧
        b1.card + c1.card = T ∧
        w1 + sb + b1.sum = d1 ∧ v1 + c1.sum = d1 ∧
        w1 + w2 = w ∧ v1 + v2 = v ∧
        1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
        3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
    intro d1 kb' c1 c2 w1 w2 v1 v2 hd1l hd1h hkb' hc_eq hcard hbs hcs hww hvv hw1l hw2l hv1l hv2l h31 h32
    refine ⟨d1, Multiset.replicate kb' w, Multiset.replicate (K - kb') w, c1, c2, w1, w2, v1, v2,
      hd1l, hd1h, ?_, hc_eq, ?_, ?_, hcs, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    · simp only [List.replicate_zero, List.nil_append, Multiset.coe_replicate]
      conv_lhs => rw [show K = kb' + (K - kb') by omega]
      rw [Multiset.replicate_add]
    · simp only [Multiset.card_replicate]; exact hcard
    · simp only [Multiset.sum_replicate, smul_eq_mul]; exact hbs
  set lo := max d_lo (max (sb + kb * w + 1) (minSum Lc kc + 1))
  set hi := min d_hi (min (sb + kb * w + w - 1) (maxSum Lc kc + v - 1))
  by_cases hgood : lo = hi →
      ¬ (lo = sb + kb * w + 1 ∧ (lo - 1 - kc) % (v - 1) = 0) ∧
      ¬ (lo = sb + kb * w + w - 1 ∧ (lo - 1 - kc) % (v - 1) = v - 2)
  · rcases h3_const_vs_const1_at_k hw3 (by omega) (by omega) hkbK hkc_le hlo_hi hgood with
      ⟨d1, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hc_eq, hc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    exact pack d1 kb c1 c2 w1 w2 v1 v2 hd1l hd1h hkbK hc_eq (by omega) hbs1 hcs1 hww hvv hw1l hw2l hv1l hv2l h31 h32
  · push Not at hgood
    rcases hgood with ⟨heq, hbad⟩
    have hlo_b1 : d_lo ≤ lo := le_max_left _ _
    have hlo_b2 : sb + kb * w + 1 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
    have hlo_c' : minSum Lc kc + 1 ≤ lo := le_trans (le_max_right _ _) (le_max_right _ _)
    have hhi_b1 : hi ≤ d_hi := min_le_left _ _
    have hhi_b2 : hi ≤ sb + kb * w + w - 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hhi_c' : hi ≤ maxSum Lc kc + v - 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    by_cases h11 : lo = sb + kb * w + 1 ∧ (lo - 1 - kc) % (v - 1) = 0
    · -- Right point-trap at lo = hi = d_hi:
      have hd_eq : lo = d_hi := by
        by_contra hne
        have hmx_eq : lo = maxSum Lc kc + v - 1 := by
          have : hi = d_hi ∨ hi = sb + kb * w + w - 1 ∨ hi = maxSum Lc kc + v - 1 := by
            clear * -; dsimp [hi]; omega
          rcases this with h | h | h <;> (clear * - h heq hne h11 hw3; omega)
        have hmx_mod := maxSum_mod_of_1w (by omega : 3 ≤ v) hLc_mem hkcL
        have hkc_le_mx := maxSum_ge_k hLc_pos hkcL
        have h1 := Nat.div_add_mod (maxSum Lc kc) (v - 1); have h2 := Nat.div_add_mod kc (v - 1)
        have hq_le : kc / (v - 1) ≤ maxSum Lc kc / (v - 1) := Nat.div_le_div_right hkc_le_mx
        have hdiff : lo - 1 - kc = (v - 1) * (maxSum Lc kc / (v - 1) - kc / (v - 1)) + (v - 2) := by
          have hmul : (v - 1) * (maxSum Lc kc / (v - 1)) =
              (v - 1) * (maxSum Lc kc / (v - 1) - kc / (v - 1)) + (v - 1) * (kc / (v - 1)) := by
            rw [← mul_add, Nat.sub_add_cancel hq_le]
          clear * - hmx_eq h1 h2 hmx_mod hmul hkc_le_mx hv4; omega
        rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h11
        clear * - h11 hv4; omega
      have hdhi_e : d_hi = sb + kb * w + 1 := by clear * - hd_eq h11; omega
      have hds_e : d_hi - sb = w * kb + 1 := by have : kb * w = w * kb := mul_comm _ _; clear * - hdhi_e hsb_lo hd_lt this; omega
      have hmod1 : (d_hi - sb) % w = 1 := by rw [hds_e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv_e : (d_hi - sb - 1) / w = kb := by rw [show d_hi - sb - 1 = w * kb by clear * - hds_e; omega, Nat.mul_div_right kb (by omega)]
      have hcm_hi := gcMinK_spec (L := Lc) (w := v) (t := d_hi) (by clear * - hhi_c hv4; omega)
      have hcM_hi := gcMaxK_spec (L := Lc) (w := v) (t := d_hi) (by clear * - hv4; omega)
        (by clear * - hd_lt hsb_lo; omega) (by clear * - hhi_c hv4; omega)
      have hkc_ge_m : gcMinK Lc v d_hi ≤ kc := by
        by_contra hlt; push Not at hlt; have := hcm_hi.2.2 kc hlt; clear * - this hhi_c' heq hd_eq hv4; omega
      have hkc_le_M : kc ≤ gcMaxK Lc v d_hi := by
        by_contra hgt; push Not at hgt; have := hcM_hi.2.2 kc hkcL hgt; clear * - this hlo_c' hd_eq; omega
      by_cases hs1 : d_hi = d_lo + 1
      · exfalso; exact hno_pt_hi (Or.inl hs1) hmod1 (by rw [hdiv_e]; exact hkc_ge_m) (by rw [hdiv_e]; exact hkc_le_M)
          (by rw [hdiv_e, ← hd_eq]; exact h11.2)
      · by_cases htop : kc = gcMaxK Lc v d_hi
        · exfalso; exact hno_pt_hi (Or.inr (by clear * - hdiv_e htop hkbT; omega)) hmod1
            (by rw [hdiv_e]; exact hkc_ge_m) (by rw [hdiv_e]; exact hkc_le_M)
            (by rw [hdiv_e, ← hd_eq]; exact h11.2)
        · have hkb1 : 1 ≤ kb := by
            by_contra h0; have : kb = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, zero_mul, add_zero] at hdhi_e; clear * - hdhi_e hsb_lo hd_lt; omega
          have hkc1_le : kc + 1 ≤ Lc.length := by have := hcM_hi.1; clear * - this hkc_le_M htop; omega
          have hmn1_le : minSum Lc (kc + 1) + 1 ≤ d_hi :=
            le_trans (Nat.add_le_add_right (minSum_mono Lc (by clear * - hkc_le_M htop; omega : kc + 1 ≤ gcMaxK Lc v d_hi)) 1) hcM_hi.2.1
          have hmn1_le2 : minSum Lc (kc + 1) + 1 ≤ d_hi - 2 := by
            by_contra hgt; push Not at hgt
            have hmn_mod := minSum_mod_of_1w (by omega : 3 ≤ v) hLc_mem hkc1_le
            have hge_k := minSum_ge_k hLc_pos hkc1_le
            have h1 := Nat.div_add_mod (minSum Lc (kc + 1)) (v - 1)
            have h2 := Nat.div_add_mod (kc + 1) (v - 1)
            have hq_le : (kc + 1) / (v - 1) ≤ minSum Lc (kc + 1) / (v - 1) := Nat.div_le_div_right hge_k
            have hmul : (v - 1) * (minSum Lc (kc + 1) / (v - 1)) =
                (v - 1) * (minSum Lc (kc + 1) / (v - 1) - (kc + 1) / (v - 1)) + (v - 1) * ((kc + 1) / (v - 1)) := by
              rw [← mul_add, Nat.sub_add_cancel hq_le]
            have hcases : minSum Lc (kc + 1) + 1 = d_hi ∨ minSum Lc (kc + 1) + 1 = d_hi - 1 := by
              clear * - hmn1_le hgt hd_lt hsb_lo; omega
            rcases hcases with hc0 | hc1
            · have hdiff : d_hi - 1 - kc = (v - 1) * (minSum Lc (kc + 1) / (v - 1) - (kc + 1) / (v - 1)) + 1 := by
                clear * - hc0 h1 h2 hmn_mod hmul hge_k hv4; omega
              rw [← hd_eq] at hdiff; rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h11; clear * - h11; omega
            · have hdiff : d_hi - 1 - kc = (v - 1) * (minSum Lc (kc + 1) / (v - 1) - (kc + 1) / (v - 1)) + 2 := by
                clear * - hc1 h1 h2 hmn_mod hmul hge_k hv4; omega
              rw [← hd_eq] at hdiff; rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h11; clear * - h11; omega
          have hmx1_ge : d_hi - 2 ≤ maxSum Lc (kc + 1) + (v - 1) :=
            le_trans (by clear * - hhi_c' heq hd_eq hv4; omega)
              (Nat.add_le_add_right (maxSum_mono Lc (by omega : kc ≤ kc + 1)) (v - 1))
          have hkc1_nJ : kc + 1 ≤ n + J := by simp only [Lc, List.length_append, List.length_replicate] at hkc1_le; exact hkc1_le
          rcases h3_const1_sub (t := d_hi - 2) (by omega : 3 ≤ v) hkc1_nJ hmn1_le2 hmx1_ge with
            ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
          have hv1_le2 : v1 ≤ v - 2 := by
            have hkc1_ge := minSum_ge_k hLc_pos hkc1_le
            have h3_le : 3 ≤ d_hi - 1 - kc := by clear * - hkc1_ge hmn1_le2; omega
            have hsub3 : d_hi - 2 - 1 - (kc + 1) = (d_hi - 1 - kc) - 3 := by clear * - h3_le; omega
            have hdv := Nat.div_add_mod (d_hi - 1 - kc) (v - 1)
            have hq1 : 1 ≤ (d_hi - 1 - kc) / (v - 1) := by
              by_contra h0; have : (d_hi - 1 - kc) / (v - 1) = 0 := Nat.eq_zero_of_not_pos h0
              rw [this, mul_zero, zero_add] at hdv; rw [← hd_eq] at hdv h3_le; clear * - hdv h11 h3_le; omega
            have hmulq := h3_mul_pred_add (a := v - 1) (b := (d_hi - 1 - kc) / (v - 1)) hq1
            have hrem3 : ((d_hi - 1 - kc) - 3) % (v - 1) = (v - 4) % (v - 1) := by
              have : (d_hi - 1 - kc) - 3 = (v - 1) * ((d_hi - 1 - kc) / (v - 1) - 1) + (v - 4) := by
                rw [← hd_eq] at hdv h3_le hmulq ⊢; clear * - hdv h11 hmulq hv4 h3_le; omega
              rw [this, Nat.mul_add_mod]
            rw [hsub3, hrem3, Nat.mod_eq_of_lt (by omega)] at hv1e; clear * - hv1e hv4; omega
          have hbs' : (w - 1) + sb + (kb - 1) * w = d_hi - 2 := by
            have h1 := h3_pred_mul_add (a := kb) (b := w) hkb1
            clear * - h1 hdhi_e hw3; omega
          exact pack (d_hi - 2) (kb - 1) c1 c2 (w - 1) 1 v1 (v - v1)
            (by clear * - hd_lt hs1; omega) (by omega) (by clear * - hkbK; omega) hc_eq
            (by clear * - hc_c hkbT hkb1; omega) hbs' hc_s
            (by clear * - hw3; omega) (by clear * - hv1h hv4; omega) (by clear * - hw3; omega) le_rfl
            hv1l (by clear * - hv1h hv4; omega) (by clear * - hw3 hv1l; omega) (by clear * - hv1_le2 hv4; omega)
    · have hww : lo = sb + kb * w + w - 1 ∧ (lo - 1 - kc) % (v - 1) = v - 2 :=
        hbad (fun h1 h2 => h11 ⟨h1, h2⟩)
      have hd_eq : lo = d_lo := by
        by_contra hne
        have hmn_eq : lo = minSum Lc kc + 1 := by
          have : lo = d_lo ∨ lo = sb + kb * w + 1 ∨ lo = minSum Lc kc + 1 := by clear * -; dsimp [lo]; omega
          rcases this with h | h | h <;> (clear * - h hne hww hw3; omega)
        have hmn_mod := minSum_mod_of_1w (by omega : 3 ≤ v) hLc_mem hkcL
        have hkc_le_mn := minSum_ge_k hLc_pos hkcL
        have h1 := Nat.div_add_mod (minSum Lc kc) (v - 1); have h2 := Nat.div_add_mod kc (v - 1)
        have hq_le : kc / (v - 1) ≤ minSum Lc kc / (v - 1) := Nat.div_le_div_right hkc_le_mn
        have hdiff : lo - 1 - kc = (v - 1) * (minSum Lc kc / (v - 1) - kc / (v - 1)) := by
          have hmul : (v - 1) * (minSum Lc kc / (v - 1)) =
              (v - 1) * (minSum Lc kc / (v - 1) - kc / (v - 1)) + (v - 1) * (kc / (v - 1)) := by
            rw [← mul_add, Nat.sub_add_cancel hq_le]
          clear * - hmn_eq h1 h2 hmn_mod hmul hkc_le_mn hv4; omega
        rw [hdiff, Nat.mul_mod_right] at hww; clear * - hww hv4; omega
      have hdlo_e : d_lo = sb + kb * w + w - 1 := by clear * - hd_eq hww; omega
      have hds_e : d_lo - sb = w * kb + (w - 1) := by
        have : kb * w = w * kb := mul_comm _ _; clear * - hdlo_e hsb_lo hw3 this; omega
      have hmod_m : (d_lo - sb) % w = w - 1 := by rw [hds_e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv_e : (d_lo - sb) / w = kb := by
        have h0 : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
        rw [hds_e, Nat.mul_add_div (by omega), h0, add_zero]
      have hcm_lo := gcMinK_spec (L := Lc) (w := v) (t := d_lo) (by clear * - hhi_c hd_lt hv4; omega)
      have hcM_lo := gcMaxK_spec (L := Lc) (w := v) (t := d_lo) (by clear * - hv4; omega)
        (by clear * - hsb_lo; omega) (by clear * - hhi_c hd_lt hv4; omega)
      have hkc_ge_m : gcMinK Lc v d_lo ≤ kc := by
        by_contra hlt; push Not at hlt; have := hcm_lo.2.2 kc hlt; clear * - this hhi_c' heq hd_eq hv4; omega
      have hkc_le_M : kc ≤ gcMaxK Lc v d_lo := by
        by_contra hgt; push Not at hgt; have := hcM_lo.2.2 kc hkcL hgt; clear * - this hlo_c' hd_eq; omega
      by_cases hs1 : d_hi = d_lo + 1
      · exfalso; exact hno_pt_lo (Or.inl hs1) hmod_m (by rw [hdiv_e]; exact hkc_ge_m) (by rw [hdiv_e]; exact hkc_le_M)
          (by rw [hdiv_e, ← hd_eq]; exact hww.2)
      · by_cases hbot : kc = gcMinK Lc v d_lo
        · exfalso; exact hno_pt_lo (Or.inr (by clear * - hdiv_e hbot hkbT; omega)) hmod_m
            (by rw [hdiv_e]; exact hkc_ge_m) (by rw [hdiv_e]; exact hkc_le_M)
            (by rw [hdiv_e, ← hd_eq]; exact hww.2)
        · have hkb1_K : kb + 1 ≤ K := by
            by_contra hgt; push Not at hgt
            have hke : kb = K := by clear * - hgt hkbK; omega
            rw [hke] at hdlo_e; clear * - hdlo_e hd_lt hhi_b; omega
          have hkc1 : 1 ≤ kc := by clear * - hkc_ge_m hbot; omega
          have hmx1_ge0 : d_lo ≤ maxSum Lc (kc - 1) + (v - 1) :=
            le_trans hcm_lo.2.1 (Nat.add_le_add_right (maxSum_mono Lc (by clear * - hkc_ge_m hbot; omega : gcMinK Lc v d_lo ≤ kc - 1)) (v - 1))
          have hmx1_ge2 : d_lo + 2 ≤ maxSum Lc (kc - 1) + (v - 1) := by
            by_contra hlt; push Not at hlt
            have hmx_mod := maxSum_mod_of_1w (by omega : 3 ≤ v) hLc_mem (le_trans (Nat.sub_le kc 1) hkcL)
            have hge_k := maxSum_ge_k hLc_pos (le_trans (Nat.sub_le kc 1) hkcL)
            have h1 := Nat.div_add_mod (maxSum Lc (kc - 1)) (v - 1)
            have h2 := Nat.div_add_mod (kc - 1) (v - 1)
            have hq_le : (kc - 1) / (v - 1) ≤ maxSum Lc (kc - 1) / (v - 1) := Nat.div_le_div_right hge_k
            have hmul : (v - 1) * (maxSum Lc (kc - 1) / (v - 1)) =
                (v - 1) * (maxSum Lc (kc - 1) / (v - 1) - (kc - 1) / (v - 1)) + (v - 1) * ((kc - 1) / (v - 1)) := by
              rw [← mul_add, Nat.sub_add_cancel hq_le]
            have hcases : maxSum Lc (kc - 1) + (v - 1) = d_lo ∨ maxSum Lc (kc - 1) + (v - 1) = d_lo + 1 := by
              clear * - hmx1_ge0 hlt; omega
            rcases hcases with hc0 | hc1
            · have hdiff : d_lo - 1 - kc = (v - 1) * (maxSum Lc (kc - 1) / (v - 1) - (kc - 1) / (v - 1)) + (v - 3) := by
                clear * - hc0 h1 h2 hmx_mod hmul hge_k hv4 hkc1; omega
              rw [← hd_eq] at hdiff; rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hww; clear * - hww hv4; omega
            · have hdiff : d_lo - 1 - kc = (v - 1) * (maxSum Lc (kc - 1) / (v - 1) - (kc - 1) / (v - 1)) + (v - 4) := by
                clear * - hc1 h1 h2 hmx_mod hmul hge_k hv4 hkc1; omega
              rw [← hd_eq] at hdiff; rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hww; clear * - hww hv4; omega
          have hmn1_le : minSum Lc (kc - 1) + 1 ≤ d_lo + 2 :=
            le_trans (Nat.add_le_add_right (minSum_mono Lc (by omega : kc - 1 ≤ kc)) 1) (by clear * - hlo_c' hd_eq; omega)
          rcases h3_const1_sub (t := d_lo + 2) (by omega : 3 ≤ v) (show kc - 1 ≤ n + J by clear * - hkc_le; omega) hmn1_le hmx1_ge2 with
            ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
          have hv1_ge2 : 2 ≤ v1 := by
            have hkc_le_mn := minSum_ge_k hLc_pos hkcL
            have hadd3 : d_lo + 2 - 1 - (kc - 1) = (d_lo - 1 - kc) + 3 := by clear * - hkc_le_mn hlo_c' hd_eq hkc1; omega
            rw [hadd3, Nat.add_mod, ← hd_eq, hww.2] at hv1e
            have hmod3 : (v - 2 + 3 % (v - 1)) % (v - 1) = 2 := by
              by_cases hv4e : v = 4
              · subst hv4e; decide
              · rw [Nat.mod_eq_of_lt (by omega : 3 < v - 1),
                  show v - 2 + 3 = (v - 1) * 1 + 2 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hmod3] at hv1e; clear * - hv1e; omega
          have hbs' : 1 + sb + (kb + 1) * w = d_lo + 2 := by
            have : (kb + 1) * w = kb * w + w := by ring
            clear * - this hdlo_e hw3; omega
          exact pack (d_lo + 2) (kb + 1) c1 c2 1 (w - 1) v1 (v - v1)
            (by omega) (by clear * - hd_lt hs1; omega) hkb1_K hc_eq
            (by clear * - hc_c hkbT hkc1; omega) hbs' hc_s
            (by clear * - hw3; omega) (by clear * - hv1h hv4; omega) le_rfl (by clear * - hw3; omega)
            hv1l (by clear * - hv1h hv4; omega) (by clear * - hv1_ge2; omega) (by clear * - hw3 hv1h hv4; omega)

/-- Closed form for `A0_m1_ge2` when `k = 2, p = q = w, s = 1` (`d = 2w + 1`, `n ≥ 2`). -/
private lemma h3_A0_m1_ge2_k2_pqw {d h w v j n : ℕ}
    (hh2 : 2 ≤ h) (hw4 : 4 ≤ w) (hpqs : w + w + 1 = d)
    (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * 2 + 1 = d) (hsumc : v * j + n = d) (hcard : 3 + (j + n) + 2 * h = w + w) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = w ::ₘ w ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate 2 w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) v
  have hLc2_s : Lc2.sum + 2 * v = d := h3_const1_sum_add_2w hj2 hsumc
  have hv_lt : v ≤ w - 1 := by
    have : v * 2 ≤ v * j := Nat.mul_le_mul_left v hj2
    omega
  have hLc2_hi : w ≤ Lc2.sum + (v - 1) - 1 := by omega
  have hpt := h3_const1_ge2_pt_gap (a := n) (b := j - 2) (w := v) (t := w) hn2 hv3 (by omega) hLc2_hi
  change gcMinK Lc2 v w + 1 ≤ gcMaxK Lc2 v w at hpt
  have hcm := gcMinK_spec (L := Lc2) (w := v) (t := w) (by omega)
  have hcM := gcMaxK_spec (L := Lc2) (w := v) (t := w) (by omega) (by omega) (by omega)
  have hhi_ge : w - 1 - 2 * h ≤ gcMaxK Lc2 v w := by
    have hcomp := minSum_add_maxSum_compl Lc2 (k := gcMaxK Lc2 v w) hcM.1
    have h1 : gcMaxK Lc2 v w = Lc2.length - gcMinK Lc2 v (Lc2.sum + v - w) := by unfold gcMaxK; rfl
    have hq_sp := gcMinK_spec (L := Lc2) (w := v) (t := Lc2.sum + v - w) (by omega)
    have hq_le : gcMinK Lc2 v (Lc2.sum + v - w) ≤ w - 4 := by
      by_contra hgt; push Not at hgt
      have hlt := hq_sp.2.2 (w - 4) hgt
      have hmx_ge : w - 4 ≤ maxSum Lc2 (w - 4) := by
        have hlen : Lc2.length = n + (j - 2) := by simp [Lc2]
        have hge : maxSum Lc2 (w - 4) ≥ minSum Lc2 (w - 4) :=
          minSum_le_maxSum (sh_const1_list_pairwise n (j - 2) v (by omega)) (by change w - 4 ≤ Lc2.length; have := hq_sp.1; omega)
        have hmn := minSum_ge_k (L := Lc2) (k := w - 4) (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) (by have := hq_sp.1; omega)
        omega
      omega
    have hlen : Lc2.length = n + (j - 2) := by simp [Lc2]
    omega
  have hLb2 : ((List.replicate 1 1 ++ List.replicate (2 - 2) w : List ℕ) : Multiset ℕ) = 0 + {1} := by simp
  by_cases hlo_le5 : gcMinK Lc2 v w ≤ w - 5
  · set base := max (gcMinK Lc2 v w) (w - 1 - 2 * h)
    set kc := if (w - 3 - base) % 2 = 0 then base else base + 1
    have hkc_lo : gcMinK Lc2 v w ≤ kc := by dsimp [kc, base]; split_ifs <;> omega
    have hkc_hi : kc ≤ gcMaxK Lc2 v w := by dsimp [kc, base]; split_ifs <;> omega
    have hkc_le5 : kc ≤ w - 5 := by dsimp [kc, base]; split_ifs <;> omega
    have hkc_ge_h : w - 1 - 2 * h ≤ kc := by dsimp [kc, base]; split_ifs <;> omega
    have hkc_par : (w - 3 - kc) % 2 = 0 := by dsimp [kc, base]; split_ifs <;> omega
    set h1 := (w - 3 - kc) / 2
    have hkc_e : kc = w - 3 - 2 * h1 := by omega
    have hc_mn : minSum Lc2 kc + 1 ≤ w := le_trans (Nat.add_le_add_right (minSum_mono Lc2 hkc_hi) 1) hcM.2.1
    have hc_mx : w ≤ maxSum Lc2 kc + (v - 1) :=
      le_trans hcm.2.1 (Nat.add_le_add_right (maxSum_mono Lc2 hkc_lo) (v - 1))
    rcases h3_const1_sub (t := w) hv3 (by have := le_trans hkc_hi hcM.1; simp [Lc2] at this; exact this) hc_mn hc_mx with
      ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, _⟩
    exact h3_A0_glue_opWB (b1 := 0) (b2 := {1}) (c1 := c1) (c2 := c2)
      (h1 := h1) (d1 := w) (w1 := 2) (w2 := w - 2) (v1 := v1) (v2 := v - v1)
      hh2 hw4 le_rfl le_rfl hpqs (by omega) le_rfl le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
      (by omega) (by omega) (by omega) (by omega) hLb2 hc_eq (by simp [hc_c]; omega)
      (by simp; omega) hc_s (by omega) (by omega) (by omega) (by omega) hv1l (by omega)
      (by omega) (by omega) (Or.inl (by omega)) (Or.inr (Or.inl (Multiset.mem_singleton_self 1)))
  · have hgt : w - 4 ≤ gcMinK Lc2 v w := by omega
    have hj2e : j = 2 ∧ h = 2 ∧ v = 5 := by
      have hlen : Lc2.length = n + (j - 2) := by simp [Lc2]
      have hprev := hcm.2.2 (gcMinK Lc2 v w - 1) (by omega)
      rw [sh_const1_list_maxSum n (j - 2) v (gcMinK Lc2 v w - 1) (by have := hcm.1; omega)] at hprev
      split_ifs at hprev with h1
      · have h2 : (w - 5) * v ≤ (gcMinK Lc2 v w - 1) * v := Nat.mul_le_mul_right v (by clear * - hgt hw4; omega)
        have h2c : (gcMinK Lc2 v w - 1) * v = v * (gcMinK Lc2 v w - 1) := mul_comm _ _
        have h3 : (w - 5) * 3 ≤ (w - 5) * v := Nat.mul_le_mul_left _ hv3
        have hw6 : 6 ≤ w := by clear * - hcard hh2 hn2 hj2; omega
        have hw7 : 7 ≤ w := by
          by_contra hlt; have hw6e : w = 6 := by clear * - hlt hw6; omega
          have hj3 : j = 3 := by clear * - hw6e hgt h1 hcard hh2 hn2; omega
          subst hw6e hj3; clear * - hsumc hpqs hcard hh2 hv3 hn2; omega
        clear * - hprev h2 h2c h3 hw7 hv3; omega
      · have hmul := h3_pred_mul_add (a := v) (b := j - 2) (by clear * - hv3; omega)
        have hmc : (j - 2) * v = v * (j - 2) := mul_comm _ _
        have h1' : (v - 1) * (j - 2) + (w - 5) + (v - 1) < w := by clear * - hprev hmul hmc hgt hw4; omega
        have hj2' : j = 2 := by
          by_contra hne
          by_cases hv4 : 4 ≤ v
          · have h2 : (v - 1) * 1 ≤ (v - 1) * (j - 2) := Nat.mul_le_mul_left _ (by clear * - hne hj2; omega)
            clear * - h1' h2 hv4 hw4; omega
          · have hv3e : v = 3 := by clear * - hv3 hv4; omega
            have hj4 : 4 ≤ j := by rw [hv3e] at hsumc; clear * - hsumc hpqs hcard hh2; omega
            have h2 : (v - 1) * 2 ≤ (v - 1) * (j - 2) := Nat.mul_le_mul_left _ (by clear * - hj4; omega)
            clear * - h1' h2 hv3e hw4; omega
        subst hj2'
        simp only [Nat.sub_self, mul_zero, zero_add] at h1'
        have hv5 : v ≤ 5 := by clear * - h1' hw4; omega
        have hn_e : n = 2 * w - 2 * h - 5 := by clear * - hcard; omega
        have hv_e : 2 * v + n = 2 * w + 1 := by clear * - hsumc hpqs; omega
        clear * - hv5 hn_e hv_e hh2; omega
    rcases hj2e with ⟨rfl, rfl, rfl⟩
    have hn_e : n = 2 * w - 9 := by clear * - hcard; omega
    have hw6 : 6 ≤ w := by clear * - hn_e hn2; omega
    have hc_eq : ((List.replicate n 1 ++ List.replicate (2 - 2) 5 : List ℕ) : Multiset ℕ) =
        Multiset.replicate (w - 4) 1 + Multiset.replicate (w - 5) 1 := by
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil, Multiset.coe_replicate]
      rw [show n = (w - 4) + (w - 5) by clear * - hn_e hw6; omega, Multiset.replicate_add]
    exact h3_A0_glue_opWB (b1 := {1}) (b2 := 0) (c1 := Multiset.replicate (w - 4) 1) (c2 := Multiset.replicate (w - 5) 1)
      (h1 := 0) (d1 := w) (w1 := 1) (w2 := w - 1) (v1 := 4) (v2 := 1)
      le_rfl hw4 le_rfl le_rfl hpqs (by clear * - hw4; omega) le_rfl le_rfl (by omega) le_rfl (by clear * - hn2; omega) hsumb hsumc hcard
      (by omega) (by clear * - hw6; omega) (by clear * - hw4; omega) (by clear * - hw4; omega) (by rw [hLb2, add_comm]) hc_eq
      (by simp only [Multiset.card_singleton, Multiset.card_replicate]; clear * - hw6; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hw4; omega)
      (by simp only [Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hw6; omega)
      (by clear * - hw4; omega) (by omega) le_rfl (by clear * - hw4; omega) (by omega) le_rfl
      (by omega) (by clear * - hw6; omega)
      (Or.inr (Or.inl (Multiset.mem_singleton_self 1))) (Or.inl le_rfl)

/-- Helper: bounds for `h3_A0_m1_ge2_dir_p` (either `gcMaxK ≥ gcMinK + 2` or the exact `p = v*kc+2, v = q+1, n = 2` exceptional case). -/
private lemma h3_A0_m1_ge2_dir_p_bounds {d h p q w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hpw0 : p % w = 0) (hqv : q ≤ v) :
    let Lc := List.replicate n 1 ++ List.replicate (j - 1) v
    (gcMinK Lc v p + 2 ≤ gcMaxK Lc v p ∨
      (n = 2 ∧ v = q + 1 ∧ 1 ≤ gcMinK Lc v p ∧ j = gcMinK Lc v p + 1 ∧
        p = v * gcMinK Lc v p + 2 ∧ gcMaxK Lc v p = gcMinK Lc v p + 1)) ∧
    p / w + gcMinK Lc v p ≤ p - 5 ∧
    (p - 1 - (gcMaxK Lc v p - 1)) % (v - 1) ≠ v - 2 ∧
    j + n - 2 ≤ gcMaxK Lc v p := by
  have hv4 : 4 ≤ v := by omega
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hdiv_w := Nat.div_add_mod p w
  have hw_le_q : w ≤ q := by
    have h1 : w ∣ p := Nat.dvd_of_mod_eq_zero hpw0
    have h2 : w ∣ p + q := ⟨k, by omega⟩
    exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h1).mp h2)
  have hqw0 : q % w = 0 := by
    have h1 : w ∣ p := Nat.dvd_of_mod_eq_zero hpw0
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h1).mp ⟨k, by omega⟩)
  have hpw_add_qw : p / w + q / w = k := by
    have hdq := Nat.div_add_mod q w
    have : w * (p / w + q / w) = w * k := by nlinarith only [hdiv_w, hpw0, hdq, hqw0, hsumb, hpqs]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) this
  have hr1 : 1 ≤ p / w := by nlinarith only [hdiv_w, hpw0, hq4, hqp]
  have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hcM := gcMaxK_spec (L := Lc) (w := v) (t := p) (by omega) (by omega) (by omega)
  have hhi_c_ge : j + n - 2 ≤ gcMaxK Lc v p := by
    have h1 : gcMaxK Lc v p = Lc.length - gcMinK Lc v (q + 1) := by unfold gcMaxK; rw [show Lc.sum + v - p = q + 1 by omega]
    have hq_sp := gcMinK_spec (L := Lc) (w := v) (t := q + 1) (by omega)
    have hq_le1 : gcMinK Lc v (q + 1) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hlt := hq_sp.2.2 1 hgt
      rw [sh_const1_list_maxSum n (j - 1) v 1 (by omega), if_pos (by omega)] at hlt
      omega
    have hlen : Lc.length = n + (j - 1) := by simp [Lc]
    omega
  have hgap2_or : gcMinK Lc v p + 2 ≤ gcMaxK Lc v p ∨
      (n = 2 ∧ v = q + 1 ∧ 1 ≤ gcMinK Lc v p ∧ j = gcMinK Lc v p + 1 ∧
        p = v * gcMinK Lc v p + 2 ∧ gcMaxK Lc v p = gcMinK Lc v p + 1) := by
    by_cases hgap2 : gcMinK Lc v p + 2 ≤ gcMaxK Lc v p
    · exact Or.inl hgap2
    · right
      have hlo_le' : gcMinK Lc v (p - 1) ≤ gcMinK Lc v p := gcMinK_mono (L := Lc) (w := v) (by omega) (by omega)
      by_cases hkc_eq : gcMinK Lc v (p - 1) = gcMinK Lc v p
      · have hgb := h3_const1_m2_gap1 (p := p - 1) (q := q + 1) (s := 1) (w := v) (k := j) (m := n)
          (by omega) (by omega) le_rfl (by omega) hv3 hj2 hn2 hsumc
        change gcMinK Lc v (p - 1) + 1 ≤ gcMaxK Lc v (p - 1 + 1) ∧
          (gcMaxK Lc v (p - 1 + 1) = gcMinK Lc v (p - 1) + 1 →
            n = 2 ∧ 1 ≤ gcMinK Lc v (p - 1) ∧ gcMinK Lc v (p - 1) ≤ j ∧
            v * gcMinK Lc v (p - 1) ≤ p - 1 ∧ p - 1 + 1 ≤ v * gcMinK Lc v (p - 1) + 2) at hgb
        rw [show p - 1 + 1 = p by omega] at hgb
        have hhi_e : gcMaxK Lc v p = gcMinK Lc v (p - 1) + 1 := by have := hgb.1; omega
        rcases hgb.2 hhi_e with ⟨hn2e, hkc1, hkc_le_j, hvk_le, hp_ub⟩
        rw [hkc_eq] at hkc1 hkc_le_j hvk_le hp_ub hhi_e
        have hp_cases : p = v * gcMinK Lc v p + 1 ∨ p = v * gcMinK Lc v p + 2 := by omega
        have hmul_sub : v * j = v * (j - gcMinK Lc v p) + v * gcMinK Lc v p := by
          rw [← mul_add, Nat.sub_add_cancel hkc_le_j]
        rcases hp_cases with hp1 | hp2
        · exfalso
          have hq_eq : v * (j - gcMinK Lc v p) = q := by omega
          have hge1 : 1 ≤ j - gcMinK Lc v p := by
            by_contra h0; have : j - gcMinK Lc v p = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, mul_zero] at hq_eq; omega
          have hj1 : j - gcMinK Lc v p = 1 := by
            by_contra hne; have : v * 2 ≤ v * (j - gcMinK Lc v p) := Nat.mul_le_mul_left v (by omega)
            omega
          have hvq : v = q := by rw [hj1, mul_one] at hq_eq; exact hq_eq
          have h1w : w ∣ v := by rw [hvq]; exact Nat.dvd_of_mod_eq_zero hqw0
          have h2w : w ∣ p := Nat.dvd_of_mod_eq_zero hpw0
          have h3w : w ∣ v * gcMinK Lc v p := dvd_mul_of_dvd_left h1w _
          have h4w : w ∣ 1 := (Nat.dvd_add_right h3w).mp (by rw [← hp1]; exact h2w)
          have := Nat.le_of_dvd one_pos h4w; omega
        · have hq_eq : v * (j - gcMinK Lc v p) = q + 1 := by omega
          have hge1 : 1 ≤ j - gcMinK Lc v p := by
            by_contra h0; have : j - gcMinK Lc v p = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, mul_zero] at hq_eq; omega
          have hj1 : j - gcMinK Lc v p = 1 := by
            by_contra hne; have : v * 2 ≤ v * (j - gcMinK Lc v p) := Nat.mul_le_mul_left v (by omega)
            omega
          have hvq : v = q + 1 := by rw [hj1, mul_one] at hq_eq; exact hq_eq
          exact ⟨hn2e, hvq, hkc1, by omega, hp2, hhi_e⟩
      · exfalso
        set kc := gcMinK Lc v p
        have hstep := gcMinK_step_le (L := Lc) (w := v) (t := p - 1)
          (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) (by omega)
        rw [show p - 1 + 1 = p by omega] at hstep
        have hkc_pos : 1 ≤ kc := by omega
        have hprev_e : gcMinK Lc v (p - 1) = kc - 1 := by omega
        have hcm_p1 := gcMinK_spec (L := Lc) (w := v) (t := p - 1) (by omega)
        have hge_p1 := hcm_p1.2.1; rw [hprev_e] at hge_p1
        have hlt_p := hcm.2.2 (kc - 1) (by omega)
        have hmx_eq : maxSum Lc (kc - 1) + v = p := by omega
        have hlen : Lc.length = n + (j - 1) := by simp [Lc]
        have hkc1_le : kc - 1 ≤ n + (j - 1) := by have := hcm.1; omega
        rw [sh_const1_list_maxSum n (j - 1) v (kc - 1) hkc1_le] at hmx_eq
        by_cases hkc_lt_j : kc < j
        · rw [if_pos (by omega)] at hmx_eq
          have hp_vk : p = v * kc := by
            have := h3_mul_pred_add (a := v) (b := kc) hkc_pos; omega
          have hmul_sub : v * j = v * (j - kc) + v * kc := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]
          have hq_eq : v * (j - kc) = q + 1 - n := by omega
          have : v * 1 ≤ v * (j - kc) := Nat.mul_le_mul_left v (by omega)
          omega
        · have hkc_ge_j : j ≤ kc := by omega
          have hkc_val : kc = n + j - 1 - q := by
            split_ifs at hmx_eq with hle
            · have hkj : kc = j := by omega
              have hp_vj : p = v * j := by
                rw [hkj] at hmx_eq
                have := h3_mul_pred_add (a := v) (b := j) (by omega)
                omega
              omega
            · have hvj := h3_mul_pred_add (a := v) (b := j) (by omega)
              omega
          have hrem_e : Lc.length - (kc + 2) = q - 2 := by omega
          have hcomp := minSum_add_maxSum_compl Lc (show kc + 2 ≤ Lc.length by omega)
          rw [hrem_e] at hcomp
          have hmx_rem : v + (q - 3) ≤ maxSum Lc (q - 2) := by
            rw [sh_const1_list_maxSum n (j - 1) v (q - 2) (by omega)]
            split_ifs with h1
            · have : v * 2 ≤ v * (q - 2) := Nat.mul_le_mul_left v (by omega)
              omega
            · have : v * 1 ≤ v * (j - 1) := Nat.mul_le_mul_left v (by omega)
              omega
          have hmn_le : minSum Lc (kc + 2) + 1 ≤ p := by omega
          have hbig := hcM.2.2 (kc + 2) (by omega) (by omega)
          omega
  have hlo_le4 : p / w + gcMinK Lc v p ≤ p - 5 := by
    have hlen : Lc.length = n + (j - 1) := by simp [Lc]
    have hq_lt_p : q + 1 ≤ p := by
      have : v * 2 ≤ v * j := Nat.mul_le_mul_left v hj2; omega
    have hqw1 : 1 ≤ q / w := by
      have hdq := Nat.div_add_mod q w
      by_contra h0; have h0' : q / w = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', hqw0, mul_zero, add_zero] at hdq; omega
    have hpw2 : 2 ≤ p / w := by
      by_contra hlt; have : p / w = 1 := by omega
      rw [this, mul_one, hpw0, add_zero] at hdiv_w; omega
    have hp8 : 8 ≤ p := by
      by_cases hw4 : 4 ≤ w
      · have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hpw2; omega
      · have hw3e : w = 3 := by omega
        subst hw3e; have hq6 : 6 ≤ q := by omega
        have : p % 3 = 0 := hpw0; omega
    by_cases hkc_big : j + 1 ≤ gcMinK Lc v p
    · have hprev := hcm.2.2 (gcMinK Lc v p - 1) (by omega)
      have hle_L : gcMinK Lc v p - 1 ≤ n + (j - 1) := by have := hcm.1; omega
      rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p - 1) hle_L, if_neg (by omega)] at hprev
      have hvj := h3_mul_pred_add (a := v) (b := j) (by omega)
      omega
    · have hkc_le_j : gcMinK Lc v p ≤ j := by omega
      have hkc_le : gcMinK Lc v p ≤ p / 4 := by
        have h1 := Nat.div_add_mod p 4; have h2 := Nat.mod_lt p (by omega : 0 < 4)
        by_cases hkj : gcMinK Lc v p = j
        · have hprev := hcm.2.2 (j - 1) (by omega)
          rw [sh_const1_list_maxSum n (j - 1) v (j - 1) (by omega), if_pos le_rfl] at hprev
          have hvj := h3_mul_pred_add (a := v) (b := j) (by omega)
          have h4j : 4 * j ≤ v * j := Nat.mul_le_mul_right j hv4
          omega
        · by_contra hgt; push Not at hgt
          have hlt := hcm.2.2 (p / 4) hgt
          rw [sh_const1_list_maxSum n (j - 1) v (p / 4) (by omega), if_pos (by omega)] at hlt
          have h3 : 4 * (p / 4) ≤ v * (p / 4) := Nat.mul_le_mul_right _ hv4
          omega
      have hkb_le : p / w ≤ p / 3 := Nat.div_le_div_left hw3 (by omega)
      by_cases hp10 : 10 ≤ p
      · omega
      · have hp89 : p = 8 ∨ p = 9 := by omega
        rcases hp89 with hp8e | hp9e
        · have hpw2e : p / w = 2 := by
            by_contra hne; have : w * 3 ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega); omega
          have hw4e : w = 4 := by rw [hpw2e, hpw0, add_zero] at hdiv_w; omega
          subst hp8e hw4e
          have hq4e : q = 4 := by omega
          subst hq4e
          have hv5 : 5 ≤ v := by
            by_contra hlt; have hv4e : v = 4 := by omega
            subst hv4e; have hk3e : k = 3 := by omega
            have : j = 2 ∨ j = 3 := by omega
            rcases this with rfl | rfl <;> omega
          have hkc1 : gcMinK Lc v 8 ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hlt := hcm.2.2 1 hgt
            rw [sh_const1_list_maxSum n (j - 1) v 1 (by omega), if_pos (by omega)] at hlt; omega
          omega
        · have hw3e : w = 3 := by
            by_contra hne; have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hpw2
            have : 4 * 2 ≤ w * 2 := Nat.mul_le_mul_right 2 (by omega)
            have hpw2' : p / w = 2 := by
              by_contra hne2; have : 4 * 3 ≤ w * (p / w) := le_trans (Nat.mul_le_mul_right 3 (by omega)) (Nat.mul_le_mul_left w (by omega)); omega
            rw [hpw2', hpw0, add_zero] at hdiv_w; omega
          subst hp9e hw3e
          have hq6 : q = 6 := by omega
          have hv6 : 6 ≤ v := by omega
          have hkc1 : gcMinK Lc v 9 ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hlt := hcm.2.2 1 hgt
            rw [sh_const1_list_maxSum n (j - 1) v 1 (by omega), if_pos (by omega)] at hlt; omega
          omega
  have hmax_pred_ok : (p - 1 - (gcMaxK Lc v p - 1)) % (v - 1) ≠ v - 2 := by
    intro hbad
    have hlen : Lc.length = n + (j - 1) := by simp [Lc]
    have h1_c : gcMaxK Lc v p = Lc.length - gcMinK Lc v (q + 1) := by unfold gcMaxK; rw [show Lc.sum + v - p = q + 1 by omega]
    have hq_sp := gcMinK_spec (L := Lc) (w := v) (t := q + 1) (by omega)
    have hq_le1 : gcMinK Lc v (q + 1) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hlt := hq_sp.2.2 1 hgt
      rw [sh_const1_list_maxSum n (j - 1) v 1 (by omega), if_pos (by omega)] at hlt; omega
    have hsum_mod : Lc.sum % (v - 1) = Lc.length % (v - 1) := by
      have := sh_const1_sub_mod (s := (Lc : Multiset ℕ)) (by omega)
        (fun y hy => sh_const1_list_mem (Multiset.mem_coe.mp hy))
      simpa using this
    have hLc_len_le : Lc.length ≤ Lc.sum := by
      have := minSum_ge_k (L := Lc) (k := Lc.length) (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) le_rfl
      simpa [minSum] using this
    have hLc_sum_eq : Lc.sum = p + q + 1 - v := by omega
    have h1 := Nat.div_add_mod Lc.sum (v - 1); have h2 := Nat.div_add_mod Lc.length (v - 1)
    have hd_le : Lc.length / (v - 1) ≤ Lc.sum / (v - 1) := Nat.div_le_div_right hLc_len_le
    obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = Lc.sum / (v - 1) - Lc.length / (v - 1) := ⟨_, rfl⟩
    have hLc_diff : Lc.sum = Lc.length + (v - 1) * Q := by
      have : (v - 1) * (Lc.sum / (v - 1)) = (v - 1) * Q + (v - 1) * (Lc.length / (v - 1)) := by
        rw [hQ_def, ← mul_add, Nat.sub_add_cancel hd_le]
      clear * - this h1 h2 hsum_mod; omega
    clear hQ_def
    by_cases hq0 : gcMinK Lc v (q + 1) = 0
    · have hge_v : q + 2 ≤ v := by
        by_contra hlt; have hge := hq_sp.2.1; rw [hq0] at hge; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add] at hge
        clear * - hge hv4 hlt; omega
      have hstep : p - 1 - (gcMaxK Lc v p - 1) = (v - 1) * Q + (v - 1 - q) := by
        clear * - h1_c hq0 hLc_sum_eq hLc_diff hge_v hhi_c_ge hlen hn2 hj2 hv4 hq4 hqp; omega
      rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hge_v hq4 hv4; omega)] at hbad
      clear * - hbad hge_v hq4 hv4; omega
    · have hq1 : gcMinK Lc v (q + 1) = 1 := by clear * - hq0 hq_le1; omega
      have hstep : p - 1 - (gcMaxK Lc v p - 1) = (v - 1) * Q + (v - q) := by
        clear * - h1_c hq1 hLc_sum_eq hLc_diff hqv hhi_c_ge hlen hn2 hj2 hv4 hq4 hqp; omega
      rw [hstep, Nat.mul_add_mod] at hbad
      by_cases hvq : v = q
      · rw [hvq, Nat.sub_self, Nat.zero_mod] at hbad; clear * - hbad hq4; omega
      · rw [Nat.mod_eq_of_lt (by clear * - hqv hvq hq4 hv4; omega)] at hbad; clear * - hbad hqv hvq hq4 hv4; omega
  exact ⟨hgap2_or, hlo_le4, hmax_pred_ok, hhi_c_ge⟩

/-- Helper: `A0_m1_ge2` when `s = 1 ∧ p % w = 0 ∧ q ≤ v` (`d1 = p, kb = p / w` or `B2b` at `q = w = 4`). -/
private lemma h3_A0_m1_ge2_dir_p {d h p q w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hpw0 : p % w = 0) (hqv : q ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv4 : 4 ≤ v := by omega
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hdiv_w := Nat.div_add_mod p w
  have hw_le_q : w ≤ q := by
    have h1 : w ∣ p := Nat.dvd_of_mod_eq_zero hpw0
    have h2 : w ∣ p + q := ⟨k, by omega⟩
    exact Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h1).mp h2)
  have hqw0 : q % w = 0 := by
    have h1 : w ∣ p := Nat.dvd_of_mod_eq_zero hpw0
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h1).mp ⟨k, by omega⟩)
  have hpw_add_qw : p / w + q / w = k := by
    have hdq := Nat.div_add_mod q w
    have : w * (p / w + q / w) = w * k := by nlinarith only [hdiv_w, hpw0, hdq, hqw0, hsumb, hpqs]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) this
  have hr1 : 1 ≤ p / w := by nlinarith only [hdiv_w, hpw0, hq4, hqp]
  have hr_le : p / w ≤ k - 1 := by
    have : 1 ≤ q / w := by have := Nat.div_add_mod q w; nlinarith only [this, hqw0, hq4]
    omega
  have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hcM := gcMaxK_spec (L := Lc) (w := v) (t := p) (by omega) (by omega) (by omega)
  have hpt := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := v) (t := p) hn2 hv3 (by omega)
    (by change p ≤ Lc.sum + (v - 1) - 1; omega)
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v p at hpt
  rcases h3_A0_m1_ge2_dir_p_bounds hh2 hq4 hqp hpqs hw3 hk3 hv3 hj2 hn2 hwv7 hsumb hsumc hcard hpw0 hqv with
    ⟨hgap2_or, hlo_le4, hmax_pred_ok, hhi_c_ge⟩
  change gcMinK Lc v p + 2 ≤ gcMaxK Lc v p ∨
    (n = 2 ∧ v = q + 1 ∧ 1 ≤ gcMinK Lc v p ∧ j = gcMinK Lc v p + 1 ∧
      p = v * gcMinK Lc v p + 2 ∧ gcMaxK Lc v p = gcMinK Lc v p + 1) at hgap2_or
  change p / w + gcMinK Lc v p ≤ p - 5 at hlo_le4
  change (p - 1 - (gcMaxK Lc v p - 1)) % (v - 1) ≠ v - 2 at hmax_pred_ok
  change j + n - 2 ≤ gcMaxK Lc v p at hhi_c_ge
  have hrun_B2 : p / w + gcMinK Lc v p ≤ p - 1 - 2 * h → p - 1 - 2 * h < p / w + gcMaxK Lc v (p + 1) →
      (p - 1 - 2 * h = p / w + gcMinK Lc v p → p < maxSum Lc (gcMinK Lc v p) + (v - 1)) →
      (p - (p - 1 - 2 * h - p / w)) % (v - 1) ≠ 0 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
        fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hloB hhiB hno_loB hpt_hi
    have hwk := h3_pred_mul_add (a := k) (b := w) (by omega)
    have hwk_c : w * k = k * w := mul_comm w k
    rcases h3_const_vs_const1_solve (n := n) (J := j - 1) (K := k - 1) (w := w) (v := v) (sb := 0)
        (d_lo := p) (d_hi := p + 1) (T := p - 1 - 2 * h) (by omega) hw3 hv4 (by omega) (by omega)
        (by clear * - hwk hwk_c hsumb hpqs hq4 hw3; omega)
        (by change p + 1 ≤ Lc.sum + v - 1; omega)
        (by simpa using hloB) (by simpa using le_of_lt hhiB)
        (fun heq => Or.inr (hno_loB (by simpa using heq)))
        (fun heq => absurd (by simpa using heq) (ne_of_lt hhiB))
        (fun _ hmod _ _ _ => by simp only [Nat.sub_zero] at hmod; omega)
        (fun _ _ _ _ hrem => by simp only [Nat.sub_zero, Nat.add_sub_cancel] at hrem; exact hpt_hi hrem) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    exact h3_A0_glue_modeB2 hh2 hq4 hqp le_rfl hpqs hw3 (by omega) le_rfl hv3 hj2 (by omega)
      hsumb hsumc hcard (by omega) hd1l hd1h (by simpa using hb_eq) hc_eq hbc_c (by omega) hcs1 hww hvv
      hw1l hw2l hv1l hv2l h31 h32
  have hrun_at_kc : ∀ kc, gcMinK Lc v p ≤ kc → kc ≤ gcMaxK Lc v p →
      p - 1 - 2 * (h - 1) ≤ p / w + kc → p / w + kc ≤ p - 3 →
      (p - 1 - (p / w + kc)) % 2 = 0 →
      (p - 1 - kc) % (v - 1) ≠ v - 2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
        fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro kc hkc_lo hkc_hi hkc_ge hkc_le hpar hnot_m
    set h1 := (p - 1 - (p / w + kc)) / 2
    have hb_eq : ((List.replicate 1 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) =
        ({1} + Multiset.replicate (p / w - 1) w) + Multiset.replicate (k - p / w) w := by
      simp only [← Multiset.coe_add, List.replicate_one, Multiset.coe_singleton, Multiset.coe_replicate]
      rw [show k - 1 = (p / w - 1) + (k - p / w) by clear * - hr1 hr_le hk3; omega, Multiset.replicate_add, add_assoc]
    have hc_mn : minSum Lc kc + 1 ≤ p := le_trans (Nat.add_le_add_right (minSum_mono Lc hkc_hi) 1) hcM.2.1
    have hc_mx : p ≤ maxSum Lc kc + (v - 1) :=
      le_trans hcm.2.1 (Nat.add_le_add_right (maxSum_mono Lc hkc_lo) (v - 1))
    rcases h3_const1_sub (t := p) hv3 (by have := le_trans hkc_hi hcM.1; simp [Lc] at this; exact this) hc_mn hc_mx with
      ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
    have hv1_le : v1 ≤ v - 2 := by have := Nat.mod_lt (p - 1 - kc) (by omega : 0 < v - 1); omega
    have hpw_mul : (p / w - 1) * w + w = w * (p / w) := by
      have := h3_pred_mul_add (a := p / w) (b := w) hr1; rw [mul_comm w (p / w)]; exact this
    exact h3_A0_glue_modeA (b1 := {1} + Multiset.replicate (p / w - 1) w) (b2 := Multiset.replicate (k - p / w) w)
      (h1 := h1) (d1 := p) (w1 := w - 1) (w2 := 1) (v1 := v1) (v2 := v - v1)
      hq4 hqp le_rfl hpqs hw3 (by omega) le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
      (by dsimp only [h1]; clear * - hr1 hkc_le hpar hq4 hqp; omega)
      (by dsimp only [h1]; clear * - hr1 hkc_ge hpar hh2 hq4 hqp; omega)
      (by dsimp only [h1]; clear * - hr1 hkc_le hpar hq4 hqp; omega) le_rfl (by omega) hb_eq hc_eq
      (by simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate, hc_c]; dsimp only [h1]; clear * - hr1 hkc_le hpar hq4 hqp; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]; clear * - hpw_mul hdiv_w hpw0 hw3; omega)
      hc_s (by omega) (by omega) (by omega) le_rfl hv1l (by omega) (by omega) (by omega)
  have hhi_mono : gcMaxK Lc v p ≤ gcMaxK Lc v (p + 1) := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega) (by omega)
  have hhi_lb : p - 2 * h ≤ p / w + gcMaxK Lc v p := by
    have hdw := Nat.mul_div_le q w
    have h3w : 3 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw3
    have hqw_nn : 0 ≤ q / w := Nat.zero_le _
    clear * - hdw h3w hqw_nn hr1 hhi_c_ge hpw_add_qw hcard hq4 hqp; omega
  rcases hgap2_or with hgap2 | ⟨hn2e, hv_q1, hkc1, hj_kc1, hp_vk2, hM_kc1⟩
  · clear hdiv_w hw_le_q hqw0 hpw_add_qw hr_le hhi_c_ge hLc_s
    by_cases htop0 : p / w + gcMaxK Lc v p = p - 2 * h
    · refine hrun_B2 (by clear * - htop0 hgap2 hh2 hr1 hq4 hqp; omega)
        (by clear * - htop0 hhi_mono hh2 hr1 hq4 hqp; omega)
        (by clear * - htop0 hgap2 hh2 hr1 hq4 hqp; omega) ?_
      have heq_kc : p - 1 - 2 * h - p / w = gcMaxK Lc v p - 1 := by clear * - htop0 hgap2 hh2 hr1 hq4 hqp; omega
      rw [heq_kc]; intro hrem
      have hle_p : gcMaxK Lc v p - 1 ≤ p - 1 := by
        have h1 := minSum_ge_k (L := Lc) (k := gcMaxK Lc v p) (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) hcM.1
        have h2 := hcM.2.1; clear * - h1 h2; omega
      have h1 : p - (gcMaxK Lc v p - 1) = (p - 1 - (gcMaxK Lc v p - 1)) + 1 := by clear * - hle_p hgap2 hq4 hqp; omega
      rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega : 1 < v - 1)] at hrem
      have hltm := Nat.mod_lt (p - 1 - (gcMaxK Lc v p - 1)) (by clear * - hv4; omega : 0 < v - 1)
      apply hmax_pred_ok
      by_cases ha : (p - 1 - (gcMaxK Lc v p - 1)) % (v - 1) = v - 2
      · exact ha
      · rw [Nat.mod_eq_of_lt (by clear * - hltm ha hv4; omega)] at hrem; clear * - hrem; omega
    · by_cases htop1 : p / w + gcMaxK Lc v p = p + 1 - 2 * h
      · by_cases hok : (p - 1 - gcMaxK Lc v p) % (v - 1) ≠ v - 2
        · exact hrun_at_kc (gcMaxK Lc v p) (by clear * - hpt; omega) le_rfl
            (by clear * - htop1 hh2 hr1 hq4 hqp; omega) (by clear * - htop1 hlo_le4 hgap2 hh2 hr1 hq4 hqp; omega)
            (by clear * - htop1 hh2 hr1 hq4 hqp; omega) hok
        · push Not at hok
          refine hrun_B2 (by clear * - htop1 hgap2 hh2 hr1 hq4 hqp; omega)
            (by clear * - htop1 hhi_mono hh2 hr1 hq4 hqp; omega) (fun heq => ?_) ?_
          · have hgc2 : gcMaxK Lc v p = gcMinK Lc v p + 2 := by clear * - heq htop1 hgap2 hh2 hr1 hq4 hqp; omega
            have hmod1 : (p - 1 - gcMinK Lc v p) % (v - 1) = 1 := by
              have hle_p : gcMaxK Lc v p ≤ p - 1 := by
                have h1 := minSum_ge_k (L := Lc) (k := gcMaxK Lc v p) (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) hcM.1
                have h2 := hcM.2.1; clear * - h1 h2; omega
              have hsub : p - 1 - gcMinK Lc v p = (p - 1 - gcMaxK Lc v p) + 2 := by clear * - hgc2 hle_p hq4 hqp; omega
              rw [hsub, Nat.add_mod, hok, Nat.mod_eq_of_lt (by clear * - hv4; omega : 2 < v - 1)]
              rw [show v - 2 + 2 = (v - 1) * 1 + 1 by clear * - hv4; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            by_contra hge; push Not at hge
            have hpeq : p = maxSum Lc (gcMinK Lc v p) + (v - 1) := by have := hcm.2.1; clear * - this hge; omega
            have hmx_mod : maxSum Lc (gcMinK Lc v p) % (v - 1) = gcMinK Lc v p % (v - 1) :=
              maxSum_mod_of_1w hv3 (fun y hy => sh_const1_list_mem hy) hcm.1
            have hsub2 : (p - 1 - gcMinK Lc v p) % (v - 1) = v - 2 := by
              have h1 := Nat.div_add_mod (maxSum Lc (gcMinK Lc v p)) (v - 1)
              have h2 := Nat.div_add_mod (gcMinK Lc v p) (v - 1)
              have hge_k := maxSum_ge_k (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) hcm.1
              have hq_le : gcMinK Lc v p / (v - 1) ≤ maxSum Lc (gcMinK Lc v p) / (v - 1) := Nat.div_le_div_right hge_k
              have hdiff : p - 1 - gcMinK Lc v p = (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1) - gcMinK Lc v p / (v - 1)) + (v - 2) := by
                have hmul : (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1)) =
                    (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1) - gcMinK Lc v p / (v - 1)) +
                    (v - 1) * (gcMinK Lc v p / (v - 1)) := by
                  rw [← mul_add, Nat.sub_add_cancel hq_le]
                clear * - hmul h1 h2 hmx_mod hpeq hge_k hv4; omega
              rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
            clear * - hmod1 hsub2 hv4; omega
          · have heq_kc : p - 1 - 2 * h - p / w = gcMaxK Lc v p - 2 := by clear * - htop1 hgap2 hh2 hr1 hq4 hqp; omega
            rw [heq_kc]
            have hle_p : gcMaxK Lc v p ≤ p - 1 := by
              have h1 := minSum_ge_k (L := Lc) (k := gcMaxK Lc v p) (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) hcM.1
              have h2 := hcM.2.1; clear * - h1 h2; omega
            have hadd3 : p - (gcMaxK Lc v p - 2) = (p - 1 - gcMaxK Lc v p) + 3 := by clear * - hle_p hgap2 hq4 hqp; omega
            rw [hadd3, Nat.add_mod, hok]
            by_cases hv4e : v = 4
            · subst hv4e; decide
            · rw [Nat.mod_eq_of_lt (by clear * - hv4 hv4e; omega : 3 < v - 1),
                show v - 2 + 3 = (v - 1) * 1 + 2 by clear * - hv4 hv4e; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4 hv4e; omega)]
              clear * - hv4 hv4e; omega
      · by_cases htop2 : p / w + gcMaxK Lc v p = p + 2 - 2 * h
        · exact hrun_at_kc (gcMaxK Lc v p - 1) (by clear * - hgap2; omega) (by clear * - hgap2; omega)
            (by clear * - htop2 hgap2 hh2 hr1 hq4 hqp; omega) (by clear * - htop2 hlo_le4 hgap2 hh2 hr1 hq4 hqp; omega)
            (by clear * - htop2 hgap2 hh2 hr1 hq4 hqp; omega) hmax_pred_ok
        · by_cases hh3 : 3 ≤ h
          · set A := max (gcMinK Lc v p) (p + 1 - 2 * h - p / w)
            set B := min (gcMaxK Lc v p) (p - 3 - p / w)
            have hAB2 : A + 2 ≤ B := by
              dsimp only [A, B]; clear * - hgap2 hlo_le4 hhi_lb htop0 htop1 htop2 hh3 hr1 hq4 hqp; omega
            set kc0 := if (p - 1 - (p / w + A)) % 2 = 0 then A else A + 1
            have hkc0_lo : A ≤ kc0 := by dsimp only [kc0]; split_ifs <;> omega
            have hkc0_le_A1 : kc0 ≤ A + 1 := by dsimp only [kc0]; split_ifs <;> omega
            have hkc0_hi : kc0 ≤ B := by dsimp only [kc0]; split_ifs <;> (clear * - hAB2; omega)
            have hkc0_par : (p - 1 - (p / w + kc0)) % 2 = 0 := by
              dsimp only [kc0]; split_ifs with h1
              · exact h1
              · have : p / w + A + 1 ≤ p - 1 := by dsimp only [A] at *; clear * - hAB2 hlo_le4 hgap2 hr1 hq4 hqp; omega
                clear * - h1 this; omega
            by_cases h0_ok : (p - 1 - kc0) % (v - 1) ≠ v - 2
            · exact hrun_at_kc kc0 (le_trans (le_max_left _ _) hkc0_lo) (le_trans hkc0_hi (min_le_left _ _))
                (by have := le_trans (le_max_right _ _) hkc0_lo; clear * - this hh2 hr1 hq4 hqp; omega)
                (by have := le_trans hkc0_hi (min_le_right _ _); clear * - this hlo_le4 hr1 hq4 hqp; omega) hkc0_par h0_ok
            · push Not at h0_ok
              by_cases hkc2 : kc0 + 2 ≤ B
              · refine hrun_at_kc (kc0 + 2) (by have := le_trans (le_max_left _ _) hkc0_lo; clear * - this; omega)
                  (le_trans hkc2 (min_le_left _ _))
                  (by have := le_trans (le_max_right _ _) hkc0_lo; clear * - this hh2 hr1 hq4 hqp; omega)
                  (by have := le_trans hkc2 (min_le_right _ _); clear * - this hlo_le4 hr1 hq4 hqp; omega)
                  (by have := le_trans hkc2 (min_le_right _ _); clear * - this hkc0_par hlo_le4 hr1 hq4 hqp; omega) ?_
                intro hbad
                have hle_p : kc0 + 2 ≤ p - 1 := by have := le_trans hkc2 (min_le_right _ _); clear * - this hlo_le4 hr1 hq4 hqp; omega
                have hsub : p - 1 - kc0 = (p - 1 - (kc0 + 2)) + 2 := by clear * - hle_p; omega
                rw [hsub, Nat.add_mod, hbad, Nat.mod_eq_of_lt (by clear * - hv4; omega : 2 < v - 1)] at h0_ok
                have : (v - 2 + 2) % (v - 1) = 1 := by
                  rw [show v - 2 + 2 = (v - 1) * 1 + 1 by clear * - hv4; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
                clear * - h0_ok this hv4; omega
              · exfalso
                have hkc0_e : kc0 = B - 1 := by clear * - hkc0_hi hkc2 hAB2 hkc0_le_A1; omega
                have hB_eq : B = gcMaxK Lc v p := by
                  by_contra hne
                  have hB3 : B = p - 3 - p / w := by dsimp only [B] at hne ⊢; clear * - hne; omega
                  have hkc0_4 : kc0 = p - 4 - p / w := by clear * - hkc0_e hB3 hlo_le4 hAB2 hr1 hq4 hqp; omega
                  have : p / w + kc0 = p - 4 := by clear * - hkc0_4 hlo_le4 hr1 hq4 hqp; omega
                  clear * - this hkc0_par hq4 hqp; omega
                rw [hB_eq] at hkc0_e
                rw [hkc0_e] at h0_ok
                exact hmax_pred_ok h0_ok
          · have hh2e : h = 2 := by clear * - hh2 hh3; omega
            set kc1 := p - 3 - p / w
            by_cases h1_ok : (p - 1 - kc1) % (v - 1) ≠ v - 2
            · exact hrun_at_kc kc1 (by dsimp only [kc1]; clear * - hlo_le4 hr1; omega)
                (by dsimp only [kc1]; clear * - hhi_lb htop0 htop1 htop2 hh2e hr1 hq4 hqp; omega)
                (by dsimp only [kc1]; clear * - hh2e hlo_le4 hr1; omega)
                (by dsimp only [kc1]; clear * - hlo_le4 hr1; omega)
                (by dsimp only [kc1]; clear * - hlo_le4 hr1; omega) h1_ok
            · push Not at h1_ok
              refine hrun_B2 (by clear * - hlo_le4 hh2e; omega)
                (by clear * - hhi_lb htop0 htop1 htop2 hh2e hhi_mono hr1 hq4 hqp; omega) (fun heq => ?_) ?_
              · have hkc_e : kc1 = gcMinK Lc v p + 2 := by dsimp only [kc1]; clear * - heq hh2e hlo_le4 hr1; omega
                have hmod1 : (p - 1 - gcMinK Lc v p) % (v - 1) = 1 := by
                  have hsub : p - 1 - gcMinK Lc v p = (p - 1 - kc1) + 2 := by dsimp only [kc1] at hkc_e ⊢; clear * - hkc_e hlo_le4 hr1; omega
                  rw [hsub, Nat.add_mod, h1_ok, Nat.mod_eq_of_lt (by clear * - hv4; omega : 2 < v - 1)]
                  rw [show v - 2 + 2 = (v - 1) * 1 + 1 by clear * - hv4; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
                by_contra hge; push Not at hge
                have hpeq : p = maxSum Lc (gcMinK Lc v p) + (v - 1) := by have := hcm.2.1; clear * - this hge; omega
                have hmx_mod : maxSum Lc (gcMinK Lc v p) % (v - 1) = gcMinK Lc v p % (v - 1) :=
                  maxSum_mod_of_1w hv3 (fun y hy => sh_const1_list_mem hy) hcm.1
                have hsub2 : (p - 1 - gcMinK Lc v p) % (v - 1) = v - 2 := by
                  have h1 := Nat.div_add_mod (maxSum Lc (gcMinK Lc v p)) (v - 1)
                  have h2 := Nat.div_add_mod (gcMinK Lc v p) (v - 1)
                  have hge_k := maxSum_ge_k (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega) hcm.1
                  have hq_le : gcMinK Lc v p / (v - 1) ≤ maxSum Lc (gcMinK Lc v p) / (v - 1) := Nat.div_le_div_right hge_k
                  have hdiff : p - 1 - gcMinK Lc v p = (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1) - gcMinK Lc v p / (v - 1)) + (v - 2) := by
                    have hmul : (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1)) =
                        (v - 1) * (maxSum Lc (gcMinK Lc v p) / (v - 1) - gcMinK Lc v p / (v - 1)) +
                        (v - 1) * (gcMinK Lc v p / (v - 1)) := by
                      rw [← mul_add, Nat.sub_add_cancel hq_le]
                    clear * - hmul h1 h2 hmx_mod hpeq hge_k hv4; omega
                  rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4; omega)]
                clear * - hmod1 hsub2 hv4; omega
              · have hadd3 : p - (p - 1 - 2 * h - p / w) = (p - 1 - kc1) + 3 := by
                  dsimp only [kc1]; clear * - hh2e hlo_le4 hr1; omega
                rw [hadd3, Nat.add_mod, h1_ok]
                by_cases hv4e : v = 4
                · subst hv4e; decide
                · rw [Nat.mod_eq_of_lt (by clear * - hv4 hv4e; omega : 3 < v - 1),
                    show v - 2 + 3 = (v - 1) * 1 + 2 by clear * - hv4 hv4e; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv4 hv4e; omega)]
                  clear * - hv4 hv4e; omega
  · have hpred_kc : (v - 1) * gcMinK Lc v p + gcMinK Lc v p = v * gcMinK Lc v p :=
      h3_pred_mul_add (a := v) (b := gcMinK Lc v p) (by clear * - hv4; omega)
    have hqw_nn : 0 ≤ q / w := Nat.zero_le _
    by_cases hq4e : q = 4
    · have hw4e : w = 4 := by
        rw [hq4e] at hw_le_q hqw0
        have : w = 3 ∨ w = 4 := by clear * - hw3 hw_le_q; omega
        rcases this with rfl | rfl
        · norm_num at hqw0
        · rfl
      have hqw1 : q / w = 1 := by rw [hq4e, hw4e]
      have hT_eq : p - 1 - 2 * h = p / w + gcMinK Lc v p := by
        clear * - hcard hpw_add_qw hqw1 hq4e hn2e hj_kc1 hr1 hq4 hqp; omega
      refine hrun_B2 (by clear * - hT_eq; omega) (by clear * - hT_eq hM_kc1 hhi_mono; omega) ?_ ?_
      · intro _
        rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p) (by clear * - hn2e hj_kc1; omega),
          if_pos (by clear * - hj_kc1; omega)]
        clear * - hp_vk2 hv4; omega
      · rw [show p - 1 - 2 * h - p / w = gcMinK Lc v p by clear * - hT_eq hr1; omega,
          show p - gcMinK Lc v p = (v - 1) * gcMinK Lc v p + 2 by clear * - hp_vk2 hpred_kc; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv_q1 hq4e; omega)]
        omega
    · have hq5 : 5 ≤ q := by clear * - hq4 hq4e; omega
      have hqw_le : q / w + 4 ≤ q := by
        have hdw := Nat.mul_div_le q w
        have h3w : 3 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw3
        by_cases hq6 : 6 ≤ q
        · clear * - hdw h3w hq6; omega
        · have hq5e : q = 5 := by clear * - hq5 hq6; omega
          have hw5e : w = 5 := by
            have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqw0)
            rw [hq5e] at hqw0 this
            have : w = 3 ∨ w = 4 ∨ w = 5 := by clear * - hw3 this; omega
            rcases this with rfl | rfl | rfl
            · norm_num at hqw0
            · norm_num at hqw0
            · rfl
          rw [hq5e, hw5e]
      have hok0 : (p - 1 - gcMinK Lc v p) % (v - 1) ≠ v - 2 := by
        rw [show p - 1 - gcMinK Lc v p = (v - 1) * gcMinK Lc v p + 1 by clear * - hp_vk2 hpred_kc; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv_q1 hq5; omega)]
        clear * - hv_q1 hq5; omega
      have hok1 : (p - 1 - (gcMinK Lc v p + 1)) % (v - 1) ≠ v - 2 := by
        rw [show p - 1 - (gcMinK Lc v p + 1) = (v - 1) * gcMinK Lc v p by clear * - hp_vk2 hpred_kc; omega,
          Nat.mul_mod_right]
        clear * - hv_q1 hq5; omega
      by_cases hpar1 : (p - 1 - (p / w + (gcMinK Lc v p + 1))) % 2 = 0
      · exact hrun_at_kc (gcMinK Lc v p + 1) (by omega) (by clear * - hM_kc1; omega)
          (by clear * - hcard hpw_add_qw hqw_le hn2e hj_kc1 hh2 hr1 hqw_nn hq5 hqp; omega)
          (by clear * - hlo_le4 hr1 hq4 hqp; omega) hpar1 hok1
      · exact hrun_at_kc (gcMinK Lc v p) le_rfl (by clear * - hM_kc1; omega)
          (by clear * - hcard hpw_add_qw hqw_le hpar1 hn2e hj_kc1 hh2 hr1 hqw_nn hq5 hqp; omega)
          (by clear * - hlo_le4 hr1 hq4 hqp; omega) (by clear * - hpar1 hlo_le4 hr1 hq4 hqp; omega) hok0

/-- Helper: right-endpoint check extracted from `h3_A0_m1_ge2_div_vltq_v3`. -/
private lemma h3_A0_m1_ge2_div_vltq_v3_not_rt {d h p q w k j n : ℕ}
    (hh2 : 2 ≤ h) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw4 : 4 ≤ w) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n)
    (hsumb : w * k + 1 = d) (hsumc : 3 * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hq5 : 5 ≤ q) (hpw_add_qw : p / w + q / w = k)
    (hhi_b_e : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - (w - 2)) = p / w)
    (hhi_op_lb : p ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - (w - 2)) +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 2) 3) 3 p + 2 * h)
    (hhi_ge_c : gcMaxK (List.replicate n 1 ++ List.replicate (j - 2) 3) 3 p ≤
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 2) 3) 3 p + 1)
    (heq : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - (w - 2)) +
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 2) 3) 3 p = p - 1 - 2 * h)
    (h2h1 : 2 * h + 1 ≤ p) :
    (p - 1 - gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 2) 3) 3 p) % 2 = 1 := by
  set Lb2 := List.replicate 1 1 ++ List.replicate (k - 2) w
  set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) 3
  set Lc2' := List.replicate (n - 1) 1 ++ List.replicate (j - 2) 3
  change gcMaxK Lb2 w (p - (w - 2)) = p / w at hhi_b_e
  change p ≤ gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2 3 p + 2 * h at hhi_op_lb
  change gcMaxK Lc2 3 p ≤ gcMaxK Lc2' 3 p + 1 at hhi_ge_c
  change gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2' 3 p = p - 1 - 2 * h at heq
  have hLc2_s : Lc2.sum + 2 * 3 = d := h3_const1_sum_add_2w hj2 hsumc
  have hLc2'_s : Lc2'.sum + 1 = Lc2.sum := by
    simp only [Lc2, Lc2', List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hlen2 : Lc2.length = n + (j - 2) := by simp [Lc2]
  have hlen2' : Lc2'.length = n - 1 + (j - 2) := by simp [Lc2']
  have hdrop : gcMaxK Lc2' 3 p + 1 = gcMaxK Lc2 3 p := by clear * - hhi_op_lb hhi_ge_c heq h2h1; omega
  by_contra hne
  have hmod0 : (p - 1 - gcMaxK Lc2' 3 p) % 2 = 0 := by omega
  have hq_rt : (q - 2) % 3 = 1 ∧ q - 2 ≤ 3 * (j - 1) := by
    by_cases hq6 : 6 ≤ q
    · exact h3_A0_ge2_b2_rt_forces_q1 (d := d - 3) (p := p - 1) (q := q - 2) (s := 1)
        (w := 3) (k := j - 1) (m := n) (by omega) le_rfl (by omega) le_rfl (by omega) hn2 (by omega)
        (by simpa [show p - 1 + 1 = p by omega, show j - 1 - 1 = j - 2 by omega] using hdrop)
        (by simpa [show p - 1 + 1 = p by omega, show j - 1 - 1 = j - 2 by omega] using hmod0)
    · exfalso
      have hq5e : q = 5 := by omega
      subst hq5e
      have h1 := gcMaxK_spec (L := Lc2) (w := 3) (t := p) (by omega) (by omega) (by omega)
      have h2 := gcMaxK_spec (L := Lc2') (w := 3) (t := p) (by omega) (by omega) (by omega)
      have hj3 : 3 ≤ j := by
        by_contra hlt; have hj2e : j = 2 := by omega
        have hle_p : minSum Lc2' (n - 1) + 1 ≤ p := by
          rw [sh_const1_list_minSum (n - 1) (j - 2) 3 (n - 1) (by omega), if_pos le_rfl]; omega
        have hge_M : n - 1 ≤ gcMaxK Lc2' 3 p := by
          by_contra hlt'; have := h2.2.2 (n - 1) (by omega) (by omega); omega
        have hle_M : gcMaxK Lc2 3 p ≤ n - 1 := by
          by_contra hgt'; have hle' := h1.2.1; have h11 := h1.1
          rw [sh_const1_list_minSum n (j - 2) 3 (gcMaxK Lc2 3 p) (by omega), if_pos (by omega)] at hle'
          omega
        omega
      have hcomp : gcMaxK Lc2 3 p = Lc2.length - gcMinK Lc2 3 3 := by
        unfold gcMaxK; rw [show Lc2.sum + 3 - p = 3 by omega]
      have hcm3 := gcMinK_spec (L := Lc2) (w := 3) (t := 3) (by omega)
      have hgc3 : gcMinK Lc2 3 3 = 1 := by
        have h1' : gcMinK Lc2 3 3 ≤ 1 := by
          by_contra hgt; push Not at hgt; have hlt := hcm3.2.2 1 hgt
          rw [sh_const1_list_maxSum n (j - 2) 3 1 (by omega), if_pos (by omega)] at hlt; omega
        have h2' : 1 ≤ gcMinK Lc2 3 3 := by
          by_contra h0; have := hcm3.2.1; rw [show gcMinK Lc2 3 3 = 0 by omega] at this
          simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add] at this; omega
        omega
      have hM_eq : gcMaxK Lc2 3 p = n + j - 3 := by omega
      have hmn_ge := h2.2.2 (n + j - 3) (by omega) (by omega)
      rw [sh_const1_list_minSum (n - 1) (j - 2) 3 (n + j - 3) (by omega), if_neg (by omega)] at hmn_ge
      omega
  have h1 : gcMaxK Lc2 3 p = Lc2.length - gcMinK Lc2 3 (q - 2) := by
    unfold gcMaxK; rw [show Lc2.sum + 3 - p = q - 2 by clear * - hLc2_s hpqs hq5; omega]
  have hlo_q2 : q / w + gcMinK Lc2 3 (q - 2) = q - 3 := by
    have hcm_le : gcMinK Lc2 3 (q - 2) ≤ Lc2.length :=
      (gcMinK_spec (L := Lc2) (w := 3) (t := q - 2) (by clear * - hLc2_s hpqs hq5 hqp; omega)).1
    have hpw_nn : 0 ≤ p / w := Nat.zero_le _
    have hqw_nn : 0 ≤ q / w := Nat.zero_le _
    clear * - hhi_b_e heq hdrop h1 hlen2 hcm_le h2h1 hpw_add_qw hcard hh2 hq5 hqp hj2 hpw_nn hqw_nn; omega
  have hkc_le : gcMinK Lc2 3 (q - 2) ≤ (q - 2 - 1) / 3 := by
    have hq6 : 6 ≤ q := by clear * - hq5 hq_rt; omega
    have hj3 : 3 ≤ j := by clear * - hq6 hq_rt; omega
    have hqb := h3_A0_ge2_gcMinK_q1 (d := d - 3) (p := p - 1) (q := q - 2) (s := 1)
      (w := 3) (k := j - 1) (m := n) (by clear * - hq6; omega) le_rfl (by clear * - hpqs hq6 hqp; omega) le_rfl
      (by clear * - hj3; omega) (by clear * - hsumc hj3; omega) hq_rt.1 hq_rt.2
    simp only [show j - 1 - 1 = j - 2 by clear * - hj3; omega] at hqb
    change gcMinK Lc2 3 (q - 2) = (q - 2 - 1) / 3 at hqb; exact le_of_eq hqb
  have hdw := Nat.mul_div_le q w
  have h4w : 4 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw4
  clear * - hlo_q2 hkc_le hdw h4w hq5; omega

/-- Helper: `v = 3` (`opWB_B2c`) branch of `h3_A0_m1_ge2_div_vltq`. -/
private lemma h3_A0_m1_ge2_div_vltq_v3 {d h p q w k j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw4 : 4 ≤ w) (hk3 : 3 ≤ k) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n)
    (hsumb : w * k + 1 = d) (hsumc : 3 * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hpw0 : p % w = 0) (_hqw0 : q % w = 0) (hq5 : 5 ≤ q) (hr1 : 1 ≤ p / w)
    (hpw_add_qw : p / w + q / w = k) (hsb_lo : (w - 2) + 2 ≤ p - 1)
    (hmod_lo : (p - 1 - (w - 2)) / w = p / w - 1 ∧ (p - 1 - (w - 2)) % w = 1)
    (hmod_hi : (p - (w - 2)) / w = p / w - 1 ∧ (p - (w - 2)) % w = 2)
    (hlo_b_e : gcMinK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - 1 - (w - 2)) = p / w - 1)
    (hhi_b_e : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - (w - 2)) = p / w)
    (hlo_b_w1 : (p - 1 - (w - 2) - 1 - gcMinK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - 1 - (w - 2))) % (w - 1) = 0)
    (hlo_le_T : gcMinK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - 1 - (w - 2)) +
      gcMinK (List.replicate n 1 ++ List.replicate (j - 2) 3) 3 (p - 1) ≤ p - 1 - 2 * h)
    (hhi_op_lb : p ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 2) w) w (p - (w - 2)) +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 2) 3) 3 p + 2 * h) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j 3 + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw3 : 3 ≤ w := by omega
  set Lb2 := List.replicate 1 1 ++ List.replicate (k - 2) w
  set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) 3
  set Lc2' := List.replicate (n - 1) 1 ++ List.replicate (j - 2) 3
  set T := p - 1 - 2 * h
  change gcMinK Lb2 w (p - 1 - (w - 2)) = p / w - 1 at hlo_b_e
  change gcMaxK Lb2 w (p - (w - 2)) = p / w at hhi_b_e
  change (p - 1 - (w - 2) - 1 - gcMinK Lb2 w (p - 1 - (w - 2))) % (w - 1) = 0 at hlo_b_w1
  change gcMinK Lb2 w (p - 1 - (w - 2)) + gcMinK Lc2 3 (p - 1) ≤ T at hlo_le_T
  change p ≤ gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2 3 p + 2 * h at hhi_op_lb
  have hpw2 : 2 ≤ p / w := by
    have hdiv_w := Nat.div_add_mod p w
    by_contra hlt; have : p / w = 1 := by clear * - hlt hr1; omega
    rw [this, mul_one, hpw0, add_zero] at hdiv_w; clear * - hdiv_w hsb_lo hw4; omega
  have h2h1 : 2 * h + 1 ≤ p := by rw [hlo_b_e] at hlo_le_T; clear * - hlo_le_T hpw2; omega
  have hLb2_s : Lb2.sum + 2 * w = d := h3_const1_sum_add_2w (by omega) hsumb
  have hLc2_s : Lc2.sum + 2 * 3 = d := h3_const1_sum_add_2w hj2 hsumc
  have hLc2'_s : Lc2'.sum + 1 = Lc2.sum := by
    simp only [Lc2, Lc2', List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hlen2 : Lc2.length = n + (j - 2) := by simp [Lc2]
  have hlen2' : Lc2'.length = n - 1 + (j - 2) := by simp [Lc2']
  have hlo_eq_c : gcMinK Lc2' 3 (p - 1) = gcMinK Lc2 3 (p - 1) := by
    have h1 := gcMinK_spec (L := Lc2) (w := 3) (t := p - 1) (by omega)
    have h2 := gcMinK_spec (L := Lc2') (w := 3) (t := p - 1) (by omega)
    have hle_len : gcMinK Lc2 3 (p - 1) ≤ Lc2'.length := by
      by_contra hgt; push Not at hgt
      have hlt := h1.2.2 (Lc2.length - 1) (by omega)
      rw [sh_const1_list_maxSum n (j - 2) 3 (Lc2.length - 1) (by omega)] at hlt
      split_ifs at hlt <;> omega
    have hA : gcMinK Lc2' 3 (p - 1) ≤ gcMinK Lc2 3 (p - 1) := by
      by_contra hgt; push Not at hgt
      have hlt := h2.2.2 (gcMinK Lc2 3 (p - 1)) hgt
      rw [sh_const1_list_maxSum (n - 1) (j - 2) 3 (gcMinK Lc2 3 (p - 1)) (by omega)] at hlt
      have hge := h1.2.1
      rw [sh_const1_list_maxSum n (j - 2) 3 (gcMinK Lc2 3 (p - 1)) (by omega)] at hge
      split_ifs at hlt hge <;> omega
    have hB : gcMinK Lc2 3 (p - 1) ≤ gcMinK Lc2' 3 (p - 1) := by
      by_contra hlt; push Not at hlt
      have hlt' := h1.2.2 (gcMinK Lc2' 3 (p - 1)) hlt
      have hle2 : gcMinK Lc2' 3 (p - 1) ≤ (n - 1) + (j - 2) := by have := h2.1; omega
      rw [sh_const1_list_maxSum n (j - 2) 3 (gcMinK Lc2' 3 (p - 1)) (by omega)] at hlt'
      have hge := h2.2.1
      rw [sh_const1_list_maxSum (n - 1) (j - 2) 3 (gcMinK Lc2' 3 (p - 1)) hle2] at hge
      split_ifs at hlt' hge <;> omega
    omega
  have hhi_ge_c : gcMaxK Lc2 3 p ≤ gcMaxK Lc2' 3 p + 1 := by
    have h1 := gcMaxK_spec (L := Lc2) (w := 3) (t := p) (by omega) (by omega) (by omega)
    have h2 := gcMaxK_spec (L := Lc2') (w := 3) (t := p) (by omega) (by omega) (by omega)
    by_cases h0 : gcMaxK Lc2 3 p = 0
    · omega
    · by_contra hgt; push Not at hgt
      have hbig := h2.2.2 (gcMaxK Lc2 3 p - 1) (by have := h1.1; omega) (by omega)
      rw [sh_const1_list_minSum (n - 1) (j - 2) 3 (gcMaxK Lc2 3 p - 1) (by have := h1.1; omega)] at hbig
      have hle := h1.2.1
      rw [sh_const1_list_minSum n (j - 2) 3 (gcMaxK Lc2 3 p) (by have := h1.1; omega)] at hle
      split_ifs at hbig hle <;> omega
  have hnot_rt_c : gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2' 3 p = T →
      (p - 1 - gcMaxK Lc2' 3 p) % 2 = 1 :=
    fun heq => h3_A0_m1_ge2_div_vltq_v3_not_rt hh2 hqp hpqs hw4 hj2 hn2 hsumb hsumc hcard hq5 hpw_add_qw hhi_b_e hhi_op_lb hhi_ge_c heq h2h1
  have hex_lo := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := p - 1 - (w - 2)) hw3 (by clear * - hk3; omega) (by clear * - hsb_lo hw4; omega) (by
    have := h3_mul_pred_add (a := w) (b := k) (by clear * - hk3; omega); clear * - this hsumb hpqs hq4 hw4; omega)
  have hex_hi := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := p - (w - 2)) hw3 (by clear * - hk3; omega) (by clear * - hsb_lo hw4; omega) (by
    have := h3_mul_pred_add (a := w) (b := k) (by clear * - hk3; omega); clear * - this hsumb hpqs hq4 hw4; omega)
  simp only [show k - 1 - 1 = k - 2 by clear * - hk3; omega] at hex_lo hex_hi
  change gcMinK Lb2 w (p - 1 - (w - 2)) = (p - 1 - (w - 2)) / w ∧ _ at hex_lo
  change _ ∧ gcMaxK Lb2 w (p - (w - 2)) = (p - (w - 2) - 2) / w + 1 at hex_hi
  by_cases hn3 : 3 ≤ n
  · rcases h3_gc_const1_const1_ge12 (a1 := 1) (b1 := k - 2) (w := w) (a2 := n - 1) (b2 := j - 2) (v := 3)
        (d_lo := p - 1) (d_hi := p) (sb := w - 2) (target := T)
        le_rfl (by clear * - hn3; omega) hw3 le_rfl (by clear * - hw4; omega) (by clear * - hq4 hqp; omega) hsb_lo
        (by change p ≤ Lb2.sum + (w - 1) - 1 + (w - 2); clear * - hLb2_s hpqs hq4 hw4; omega)
        (by change p ≤ Lc2'.sum + (3 - 1) - 1; clear * - hLc2'_s hLc2_s hpqs hq5; omega)
        (fun _ => by rw [hmod_hi.2]; clear * - hw4; omega) (fun _ _ => by rw [hmod_lo.2]; clear * - hw4; omega)
        (by change gcMinK Lb2 w (p - 1 - (w - 2)) + gcMinK Lc2' 3 (p - 1) ≤ T; rw [hlo_eq_c]; exact hlo_le_T)
        (by change T ≤ gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2' 3 p; clear * - hhi_op_lb hhi_ge_c h2h1; omega)
        (fun heq => Or.inr (by
          change gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2' 3 p = T at heq
          have h1 := hnot_rt_c heq; dsimp only [Lc2'] at h1; clear * - h1; omega))
        (fun _ => Or.inl (by change 1 + (p - 1 - (w - 2) - 1 - gcMinK Lb2 w (p - 1 - (w - 2))) % (w - 1) ≤ w - 2; rw [hlo_b_w1]; clear * - hw4; omega)) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    have hc_eq' : ((List.replicate n 1 ++ List.replicate (j - 2) 3 : List ℕ) : Multiset ℕ) = c1 + (1 ::ₘ c2) := by
      simp only [← Multiset.coe_add, Multiset.coe_replicate] at hc_eq ⊢
      rw [show n = 1 + (n - 1) by clear * - hn3; omega, Multiset.replicate_add, Multiset.replicate_one, add_assoc, hc_eq,
        Multiset.singleton_add, Multiset.add_cons]
    exact h3_A0_glue_opWB (c2 := 1 ::ₘ c2) (h1 := h - 1) (d1 := d1)
      hh2 hq4 hqp le_rfl hpqs hw3 (by clear * - hk3; omega) le_rfl le_rfl hj2 (by clear * - hn2; omega) hsumb hsumc hcard
      le_rfl (by clear * - h2h1 hh2; omega) hd1l (by clear * - hd1h hq4 hqp; omega) hb_eq hc_eq' (by clear * - hbc_c h2h1 hh2; omega) hbs1 hcs1 hww hvv
      hw1l hw2l hv1l hv2l h31 h32 (Or.inl (by clear * - hh2; omega)) (Or.inr (Or.inr (Multiset.mem_cons_self 1 c2)))
  · have hn2e : n = 2 := by clear * - hn2 hn3; omega
    subst hn2e
    have hex_c_lo := h3_const1_m1_exact_le (w := 3) (k := j - 1) (t := p - 1) le_rfl (by clear * - hj2; omega) (by clear * - hq4 hqp; omega) (by clear * - hsumc hpqs hq5; omega)
    have hex_c_hi := h3_const1_m1_exact_le (w := 3) (k := j - 1) (t := p) le_rfl (by clear * - hj2; omega) (by clear * - hq4 hqp; omega) (by clear * - hsumc hpqs hq5; omega)
    simp only [show j - 1 - 1 = j - 2 by clear * - hj2; omega] at hex_c_lo hex_c_hi
    change gcMinK Lc2' 3 (p - 1) = (p - 1) / 3 ∧ _ at hex_c_lo
    change _ ∧ gcMaxK Lc2' 3 p = (p - 2) / 3 + 1 at hex_c_hi
    rcases h3_gc_const1_const1_11 (b1 := k - 2) (b2 := j - 2) (w := w) (v := 3)
        (d_lo := p - 1) (d_hi := p) (sb := w - 2) (target := T)
        hw3 le_rfl (by clear * - hw4; omega) (by clear * - hq4 hqp; omega) hsb_lo
        (by have hmw := h3_mul_pred_add (a := w) (b := k) (by clear * - hk3; omega); rw [show k - 2 + 1 = k - 1 by clear * - hk3; omega]; clear * - hmw hsumb hpqs hq4 hw4; omega)
        (by rw [show j - 2 + 1 = j - 1 by clear * - hj2; omega]; clear * - hsumc hpqs hq5; omega)
        (by rw [← hex_lo.1, ← hex_c_lo.1, hlo_eq_c]; exact hlo_le_T)
        (by rw [← hex_hi.2, ← hex_c_hi.2]; clear * - hhi_op_lb hhi_ge_c h2h1; omega)
        (fun _ => Or.inl (by rw [hmod_lo.2]; clear * - hw4; omega))
        (fun heq => Or.inr (Or.inl (by
          have heq' : gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2' 3 p = T := by
            rw [hex_hi.2, hex_c_hi.2]; exact heq
          have hrt1 := hnot_rt_c heq'
          rw [hex_c_hi.2] at hrt1
          clear * - hrt1; omega))) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    have hc_eq' : ((List.replicate 2 1 ++ List.replicate (j - 2) 3 : List ℕ) : Multiset ℕ) = c1 + (1 ::ₘ c2) := by
      simp only [← Multiset.coe_add, Multiset.coe_replicate] at hc_eq ⊢
      have hrep2 : Multiset.replicate 2 1 = {1} + Multiset.replicate 1 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Multiset.replicate_add, Multiset.replicate_one]
      rw [hrep2, add_assoc, hc_eq, Multiset.singleton_add, Multiset.add_cons]
    exact h3_A0_glue_opWB (c2 := 1 ::ₘ c2) (h1 := h - 1) (d1 := d1)
      hh2 hq4 hqp le_rfl hpqs hw3 (by clear * - hk3; omega) le_rfl le_rfl hj2 (by omega) hsumb hsumc hcard
      le_rfl (by clear * - h2h1 hh2; omega) hd1l (by clear * - hd1h hq4 hqp; omega) hb_eq hc_eq' (by clear * - hbc_c h2h1 hh2; omega) hbs1 hcs1 hww hvv
      hw1l hw2l hv1l hv2l h31 h32 (Or.inl (by clear * - hh2; omega)) (Or.inr (Or.inr (Multiset.mem_cons_self 1 c2)))

/-- Helper: `p - 4 ≤ lo_op` direct Mode A branch extracted from `h3_A0_m1_ge2_div_vltq`. -/
private lemma h3_A0_m1_ge2_div_vltq_hi_lo {d h p q w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hpw0 : p % w = 0) (hqw0 : q % w = 0) (hvltq : v < q) (hr1 : 1 ≤ p / w) (hpw_add_qw : p / w + q / w = k)
    (hlo4 : p - 4 ≤ p / w - 1 + gcMinK (List.replicate n 1 ++ List.replicate (j - 2) v) v (p - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) v
  change p - 4 ≤ p / w - 1 + gcMinK Lc2 v (p - 1) at hlo4
  have hdiv_w := Nat.div_add_mod p w
  have hLc2_s : Lc2.sum + 2 * v = d := h3_const1_sum_add_2w hj2 hsumc
  set kc := p - 3 - p / w
  have hkc_le_kc2 : kc ≤ gcMinK Lc2 v (p - 1) := by dsimp only [kc]; clear * - hlo4 hr1; omega
  have hcm2 := gcMinK_spec (L := Lc2) (w := v) (t := p - 1) (by omega)
  have hlen2 : Lc2.length = n + (j - 2) := by simp [Lc2]
  have hp8 : 8 ≤ p := by
    have hpw2 : 2 ≤ p / w := by
      by_contra hlt; have : p / w = 1 := by omega
      have hp_w : p = w := by rw [this, mul_one, hpw0, add_zero] at hdiv_w; exact hdiv_w.symm
      have hqw1 : q / w = 1 := by
        have hdq := Nat.div_add_mod q w
        by_contra hne; have : w * 2 ≤ w * (q / w) := Nat.mul_le_mul_left w (by omega); omega
      omega
    by_contra hlt
    by_cases hw4 : 4 ≤ w
    · have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hpw2; omega
    · have hw3e : w = 3 := by omega
      subst hw3e; have hp6 : p = 6 := by omega
      have hq6 : q = 6 := by omega
      have hk4 : k = 4 := by omega
      omega
  have hkc2_big : j - 1 ≤ gcMinK Lc2 v (p - 1) := by
    by_contra hlt; push Not at hlt
    have hkc2_pos : 1 ≤ gcMinK Lc2 v (p - 1) := by
      by_contra h0; have : gcMinK Lc2 v (p - 1) = 0 := Nat.eq_zero_of_not_pos h0
      have hge := hcm2.2.1; rw [this] at hge
      simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil, zero_add] at hge; omega
    have hprev := hcm2.2.2 (gcMinK Lc2 v (p - 1) - 1) (by omega)
    rw [sh_const1_list_maxSum n (j - 2) v (gcMinK Lc2 v (p - 1) - 1) (by have := hcm2.1; omega), if_pos (by omega)] at hprev
    have hmul := h3_mul_pred_add (a := v) (b := gcMinK Lc2 v (p - 1)) hkc2_pos
    have hmc : (gcMinK Lc2 v (p - 1) - 1) * v = v * (gcMinK Lc2 v (p - 1) - 1) := mul_comm _ _
    have hvk : v * gcMinK Lc2 v (p - 1) ≤ p - 1 := by clear * - hprev hmul hmc hv3; omega
    by_cases hw4 : 4 ≤ w
    · have h1 : 4 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw4
      have h2 : 3 * gcMinK Lc2 v (p - 1) ≤ v * gcMinK Lc2 v (p - 1) := Nat.mul_le_mul_right _ hv3
      clear * - h1 h2 hvk hdiv_w hpw0 hlo4 hr1 hp8; omega
    · have hv4 : 4 ≤ v := by clear * - hwv7 hw4; omega
      have h1 : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3
      have h2 : 4 * gcMinK Lc2 v (p - 1) ≤ v * gcMinK Lc2 v (p - 1) := Nat.mul_le_mul_right _ hv4
      clear * - h1 h2 hvk hdiv_w hpw0 hlo4 hr1 hp8; omega
  have hprev := hcm2.2.2 (gcMinK Lc2 v (p - 1) - 1) (by omega)
  rw [sh_const1_list_maxSum n (j - 2) v (gcMinK Lc2 v (p - 1) - 1) (by have := hcm2.1; omega)] at hprev
  have hvj_sub : (v - 1) * (j - 1) ≤ p / w + 2 := by
    have hv1 := h3_pred_mul_add (a := v) (b := j - 1) (by omega)
    have hmul := h3_mul_pred_add (a := v) (b := j - 1) (by omega)
    rw [show j - 1 - 1 = j - 2 by omega] at hmul
    split_ifs at hprev with h1
    · have : gcMinK Lc2 v (p - 1) = j - 1 := by omega
      rw [this, show j - 1 - 1 = j - 2 by omega] at hprev
      clear * - hprev hv1 hmul hlo4 hr1 this hj2 hv3; omega
    · clear * - hprev hv1 hmul hlo4 hr1 hj2 hv3; omega
  have hvj_eq : (v - 1) * j = p / w + q / w + 2 * h + 2 := by
    have hv1 := h3_pred_mul_add (a := v) (b := j) (by omega); clear * - hv1 hsumc hpqs hcard hpw_add_qw; omega
  have hv_sub_id : (v - 1) * j = (v - 1) * (j - 1) + (v - 1) := (h3_mul_pred_add (a := v - 1) (b := j) (by omega)).symm
  have hq2h_ub : q / w + 2 * h ≤ v - 1 := by clear * - hvj_sub hvj_eq hv_sub_id; omega
  have hqw_nn : 0 ≤ q / w := Nat.zero_le _
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hLb_s : (List.replicate 1 1 ++ List.replicate (k - 1) w).sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hlo_c : gcMinK Lc v p ≤ kc := by
    have h1 := h3_lo_p_le_sub3 (sh_const1_list_pairwise 1 (k - 1) w (by omega))
      (sh_const1_list_pairwise n (j - 1) v (by omega))
      (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
      (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega)
      hw3 hv3 hh2 hq4 hqp le_rfl hpqs hLb_s hLc_s (by simp; omega)
    have hexp := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
    rw [hexp.1] at h1; change p / w + gcMinK Lc v p ≤ p - 3 at h1; dsimp only [kc]; clear * - h1 hr1; omega
  have hhi_c : kc ≤ gcMaxK Lc v p := by
    have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 2) (w := v) (t := p - 1) hn2 hv3 (by omega)
      (by change p - 1 ≤ Lc2.sum + (v - 1) - 1; omega)
    change gcMinK Lc2 v (p - 1) + 1 ≤ gcMaxK Lc2 v (p - 1) at hpt_c
    have hc_mono : gcMaxK Lc2 v (p - 1) ≤ gcMaxK Lc2 v p := gcMaxK_mono (L := Lc2) (w := v) (by omega) (by omega) (by omega) (by omega)
    have hle2 : kc ≤ gcMaxK Lc2 v p := by clear * - hkc_le_kc2 hpt_c hc_mono; omega
    have hcM2 := gcMaxK_spec (L := Lc2) (w := v) (t := p) (by omega) (by omega) (by omega)
    have hcM1 := gcMaxK_spec (L := Lc) (w := v) (t := p) (by omega) (by omega) (by omega)
    have hLc_app : Lc = Lc2 ++ [v] := by
      dsimp only [Lc, Lc2]; rw [List.append_assoc, show j - 1 = (j - 2) + 1 by omega, List.replicate_succ']
    have hmn_eq : minSum Lc kc = minSum Lc2 kc := by
      unfold minSum; rw [hLc_app, List.take_append_of_le_length (le_trans hle2 hcM2.1)]
    have hmn_le : minSum Lc kc + 1 ≤ p := by
      rw [hmn_eq]; exact le_trans (Nat.add_le_add_right (minSum_mono Lc2 hle2) 1) hcM2.2.1
    by_contra hgt; push Not at hgt
    have hbig := hcM1.2.2 kc (by rw [hLc_app, List.length_append]; have := le_trans hle2 hcM2.1; omega) hgt
    omega
  have hcm1 := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hcM1 := gcMaxK_spec (L := Lc) (w := v) (t := p) (by omega) (by omega) (by omega)
  have hc_mn : minSum Lc kc + 1 ≤ p := le_trans (Nat.add_le_add_right (minSum_mono Lc hhi_c) 1) hcM1.2.1
  have hc_mx : p ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm1.2.1 (Nat.add_le_add_right (maxSum_mono Lc hlo_c) (v - 1))
  rcases h3_const1_sub (t := p) hv3 (by have := le_trans hhi_c hcM1.1; simp [Lc] at this; exact this) hc_mn hc_mx with
    ⟨c1, c2, v1, hc_eq, hc_c, hc_s, hv1l, hv1h, hv1e⟩
  have hv1_le2 : v1 ≤ v - 2 := by
    have hpw_le_p : p / w + 3 ≤ p := by
      have : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3; clear * - this hdiv_w hpw0 hp8; omega
    have hdiff : p - 1 - kc = (v - 1) * (j - 1) + ((v - 1) - (q / w + 2 * h)) := by
      dsimp only [kc]; clear * - hpw_le_p hvj_eq hv_sub_id hq2h_ub hr1 hqw_nn hq4 hqp; omega
    rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hq2h_ub hqw_nn hh2; omega)] at hv1e
    clear * - hv1e hq2h_ub hqw_nn hh2; omega
  have hb_eq : ((List.replicate 1 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) =
      ({1} + Multiset.replicate (p / w - 1) w) + Multiset.replicate (k - p / w) w := by
    simp only [← Multiset.coe_add, List.replicate_one, Multiset.coe_singleton, Multiset.coe_replicate]
    rw [show k - 1 = (p / w - 1) + (k - p / w) by clear * - hr1 hqw_nn hpw_add_qw hk3; omega, Multiset.replicate_add, add_assoc]
  have hpw_mul : (p / w - 1) * w + w = w * (p / w) := by
    have := h3_pred_mul_add (a := p / w) (b := w) hr1; rw [mul_comm w (p / w)]; exact this
  exact h3_A0_glue_modeA (b1 := {1} + Multiset.replicate (p / w - 1) w) (b2 := Multiset.replicate (k - p / w) w)
    (h1 := 1) (d1 := p) (w1 := w - 1) (w2 := 1) (v1 := v1) (v2 := v - v1)
    hq4 hqp le_rfl hpqs hw3 (by omega) le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
    le_rfl (by omega) (by omega) le_rfl (by omega) hb_eq hc_eq
    (by simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate, hc_c]; dsimp only [kc]; clear * - hr1 hp8 hdiv_w hpw0 hw3; have : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3; omega)
    (by simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]; clear * - hpw_mul hdiv_w hpw0 hw3; omega)
    hc_s (by omega) (by omega) (by omega) le_rfl hv1l (by omega) (by omega) (by omega)

/-- Helper: `A0_m1_ge2` when `s = 1 ∧ p % w = 0 ∧ v < q` (`k ≥ 3`). Closed by 10-line explicit
    `w = 4, v = 3, q = 4` formula or `opWB_b` (`ge12_A`, `B2b`, `B2c_ge12`, `B2c_gc11`). -/
private lemma h3_A0_m1_ge2_div_vltq {d h p q w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hpw0 : p % w = 0) (hvltq : v < q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h434 : w = 4 ∧ v = 3 ∧ q = 4
  · rcases h434 with ⟨rfl, rfl, rfl⟩
    have hb_eq : ((List.replicate 1 1 ++ List.replicate (k - 2) 4 : List ℕ) : Multiset ℕ) =
        Multiset.replicate (k - 2) 4 + {1} := by
      simp only [← Multiset.coe_add, List.replicate_one, Multiset.coe_singleton, Multiset.coe_replicate]; abel
    have hc_eq : ((List.replicate n 1 ++ List.replicate (j - 2) 3 : List ℕ) : Multiset ℕ) =
        (Multiset.replicate n 1 + Multiset.replicate (j - 2) 3) + 0 := by
      simp only [← Multiset.coe_add, Multiset.coe_replicate, add_zero]
    exact h3_A0_glue_opWB (h1 := h - 1) (d1 := p) (w1 := 2) (w2 := 2) (v1 := 1) (v2 := 2)
      hh2 le_rfl hqp le_rfl hpqs (by omega) (by omega) le_rfl (by omega) hj2 (by omega)
      hsumb hsumc hcard le_rfl (by omega) (by omega) (by omega) hb_eq hc_eq
      (by simp; omega)
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega)
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (Or.inl (Multiset.mem_singleton_self 1)))
  · set Lb2 := List.replicate 1 1 ++ List.replicate (k - 2) w
    set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) v
    have hdiv_w := Nat.div_add_mod p w
    have hqw0 : q % w = 0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero hpw0)).mp ⟨k, by omega⟩)
    have hpw_add_qw : p / w + q / w = k := by
      have hdq := Nat.div_add_mod q w
      have : w * (p / w + q / w) = w * k := by nlinarith only [hdiv_w, hpw0, hdq, hqw0, hsumb, hpqs]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) this
    have hr1 : 1 ≤ p / w := by nlinarith only [hdiv_w, hpw0, hq4, hqp]
    have hq_w_1 : 1 ≤ q / w := by have := Nat.div_add_mod q w; nlinarith only [this, hqw0, hq4]
    have hLb2_s : Lb2.sum + 2 * w = d := h3_const1_sum_add_2w (by omega) hsumb
    have hLc2_s : Lc2.sum + 2 * v = d := h3_const1_sum_add_2w hj2 hsumc
    have hsb_lo : (w - 2) + 2 ≤ p - 1 := by
      by_contra hlt; push Not at hlt
      have hp_w : p = w := by
        by_cases hp2 : 2 ≤ p / w
        · have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hp2; omega
        · have : p / w = 1 := by omega
          rw [this, mul_one, hpw0, add_zero] at hdiv_w; exact hdiv_w.symm
      have hq_w : q = w := by
        have hdq := Nat.div_add_mod q w
        by_cases hq2 : 2 ≤ q / w
        · have : w * 2 ≤ w * (q / w) := Nat.mul_le_mul_left w hq2; omega
        · have : q / w = 1 := by omega
          rw [this, mul_one, hqw0, add_zero] at hdq; exact hdq.symm
      have : w * 3 ≤ w * k := Nat.mul_le_mul_left w hk3; omega
    have hmod_lo : (p - 1 - (w - 2)) / w = p / w - 1 ∧ (p - 1 - (w - 2)) % w = 1 := by
      have hmul := h3_mul_pred_add (a := w) (b := p / w) hr1
      have h1 : p - 1 - (w - 2) = w * (p / w - 1) + 1 := by omega
      have h0 : 1 / w = 0 := Nat.div_eq_of_lt (by omega)
      exact ⟨by rw [h1, Nat.mul_add_div (by omega), h0, add_zero],
        by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
    have hmod_hi : (p - (w - 2)) / w = p / w - 1 ∧ (p - (w - 2)) % w = 2 := by
      have hmul := h3_mul_pred_add (a := w) (b := p / w) hr1
      have h1 : p - (w - 2) = w * (p / w - 1) + 2 := by omega
      have h0 : 2 / w = 0 := Nat.div_eq_of_lt (by omega)
      exact ⟨by rw [h1, Nat.mul_add_div (by omega), h0, add_zero],
        by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
    have hex_lo := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := p - 1 - (w - 2)) hw3 (by omega) (by omega) (by
      have := h3_mul_pred_add (a := w) (b := k) (by omega); omega)
    have hex_hi := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := p - (w - 2)) hw3 (by omega) (by omega) (by
      have := h3_mul_pred_add (a := w) (b := k) (by omega); omega)
    simp only [show k - 1 - 1 = k - 2 by omega] at hex_lo hex_hi
    have hhi_b_e : gcMaxK Lb2 w (p - (w - 2)) = p / w := by
      rw [hex_hi.2]
      have hmul := h3_mul_pred_add (a := w) (b := p / w) hr1
      have h1 : p - (w - 2) - 2 = w * (p / w - 1) := by omega
      rw [h1, Nat.mul_div_right _ (by omega)]; omega
    have hlo_b_e : gcMinK Lb2 w (p - 1 - (w - 2)) = p / w - 1 := by rw [hex_lo.1, hmod_lo.1]
    have hlo_b_w1 : (p - 1 - (w - 2) - 1 - gcMinK Lb2 w (p - 1 - (w - 2))) % (w - 1) = 0 := by
      rw [hlo_b_e]
      have hmul := h3_mul_pred_add (a := w) (b := p / w) hr1
      have hpred := h3_pred_mul_add (a := w) (b := p / w - 1) (by omega)
      have h1 : p - 1 - (w - 2) - 1 - (p / w - 1) = (w - 1) * (p / w - 1) := by omega
      rw [h1, Nat.mul_mod_right]
    set lo_op := gcMinK Lb2 w (p - 1 - (w - 2)) + gcMinK Lc2 v (p - 1)
    set hi_op := gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2 v p
    have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 2) (w := v) (t := p - 1) hn2 hv3 (by omega)
      (by change p - 1 ≤ Lc2.sum + (v - 1) - 1; omega)
    change gcMinK Lc2 v (p - 1) + 1 ≤ gcMaxK Lc2 v (p - 1) at hpt_c
    have hc_mono : gcMaxK Lc2 v (p - 1) ≤ gcMaxK Lc2 v p := gcMaxK_mono (L := Lc2) (w := v) (by omega) (by omega) (by omega) (by omega)
    have hgap2 : lo_op + 2 ≤ hi_op := by omega
    have hq_ne4 : q ≠ 4 := by
      intro hq4e; subst hq4e
      have hw4e : w = 4 := by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hqw0); omega
      exact h434 ⟨hw4e, by omega, rfl⟩
    have hq5 : 5 ≤ q := by omega
    have hhi_op_lb : p ≤ hi_op + 2 * h := by
      have h1 : gcMaxK Lc2 v p = Lc2.length - gcMinK Lc2 v (q + 1 - v) := by
        unfold gcMaxK; rw [show Lc2.sum + v - p = q + 1 - v by omega]
      have hq_sp := gcMinK_spec (L := Lc2) (w := v) (t := q + 1 - v) (by omega)
      have hlen : Lc2.length = n + (j - 2) := by simp [Lc2]
      have hq_le : q / w + gcMinK Lc2 v (q + 1 - v) ≤ q - 3 := by
        have hdw := Nat.mul_div_le q w
        by_cases hm0 : gcMinK Lc2 v (q + 1 - v) = 0
        · have h3w : 3 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw3
          rw [hm0]; omega
        · set m := gcMinK Lc2 v (q + 1 - v)
          have hprev := hq_sp.2.2 (m - 1) (by omega)
          rw [sh_const1_list_maxSum n (j - 2) v (m - 1) (by have := hq_sp.1; omega)] at hprev
          split_ifs at hprev with htle
          · have hmul : v * (m + 1) = v * (m - 1) + 2 * v := by
              have h1 := h3_mul_pred_add (a := v) (b := m) (by omega)
              have h2 : v * (m + 1) = v * m + v := by ring
              omega
            have hmc : (m - 1) * v = v * (m - 1) := mul_comm _ _
            have hvm : v * (m + 1) ≤ q + 1 := by omega
            by_cases hv4 : 4 ≤ v
            · have h4m : 4 * (m + 1) ≤ v * (m + 1) := Nat.mul_le_mul_right _ hv4
              have h3w : 3 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw3
              omega
            · have hv3e : v = 3 := by omega
              have hw4 : 4 ≤ w := by omega
              have h3m : 3 * (m + 1) ≤ v * (m + 1) := Nat.mul_le_mul_right _ hv3
              have h4w : 4 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw4
              omega
          · have hmul : v * j = v * (j - 2) + 2 * v := by
              have := h3_pred2_mul_add (a := j) (b := v) hj2; rw [mul_comm j v, mul_comm (j - 2) v] at this; exact this.symm
            have hmc : (j - 2) * v = v * (j - 2) := mul_comm _ _
            omega
      dsimp only [hi_op]; rw [hhi_b_e, h1, hlen]; clear * - hq_le hpw_add_qw hcard hq5 hj2; omega
    have hrun_opWB_A : ∀ h1, 1 ≤ h1 → h1 ≤ h - 2 → 2 * h1 + 3 ≤ p →
        lo_op ≤ p - 3 - 2 * h1 → p - 3 - 2 * h1 < hi_op →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
          fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
          fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro h1 hh1 hh1_hi h2h1 hloT hhiT
      dsimp only [lo_op, hi_op] at hloT hhiT
      rcases h3_gc_const1_const1_ge12 (a1 := 1) (b1 := k - 2) (w := w) (a2 := n) (b2 := j - 2) (v := v)
          (d_lo := p - 1) (d_hi := p) (sb := w - 2) (target := p - 3 - 2 * h1)
          le_rfl hn2 hw3 hv3 hwv7 (by omega) hsb_lo
          (by change p ≤ Lb2.sum + (w - 1) - 1 + (w - 2); omega)
          (by change p ≤ Lc2.sum + (v - 1) - 1; omega)
          (fun _ => by rw [hmod_hi.2]; omega) (fun _ _ => by rw [hmod_lo.2]; omega)
          hloT (le_of_lt hhiT)
          (fun heq => by change gcMaxK Lb2 w (p - (w - 2)) + gcMaxK Lc2 v p = p - 3 - 2 * h1 at heq; omega)
          (fun _ => Or.inl (by rw [hlo_b_w1]; omega)) with
        ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
      exact h3_A0_glue_opWB hh2 hq4 hqp le_rfl hpqs hw3 (by omega) le_rfl hv3 hj2 (by omega)
        hsumb hsumc hcard (by omega) h2h1 hd1l (by omega) hb_eq hc_eq hbc_c hbs1 hcs1 hww hvv
        hw1l hw2l hv1l hv2l h31 h32 (Or.inl hh1) (Or.inl (by omega))
    have hpw2 : 2 ≤ p / w := by
      by_contra hlt; have : p / w = 1 := by clear * - hlt hr1; omega
      rw [this, mul_one, hpw0, add_zero] at hdiv_w; clear * - hdiv_w hsb_lo hw3; omega
    by_cases h_b2 : lo_op ≤ p - 1 - 2 * h
    · set T := p - 1 - 2 * h
      have hlo_le_T : lo_op ≤ T := h_b2
      have h2h1 : 2 * h + 1 ≤ p := by
        dsimp only [lo_op] at h_b2; rw [hlo_b_e] at h_b2; clear * - h_b2 hpw2; omega
      have hT_lt_hi : T < hi_op := by omega
      by_cases hv4 : 4 ≤ v
      · have hhi_div : (p - (w - 2) - 1) / w = p / w - 1 := by
          have hmul := h3_mul_pred_add (a := w) (b := p / w) hr1
          have h1 : p - (w - 2) - 1 = w * (p / w - 1) + 1 := by omega
          have h0 : 1 / w = 0 := Nat.div_eq_of_lt (by omega)
          rw [h1, Nat.mul_add_div (by omega), h0, add_zero]
        have hwk2 := h3_pred2_mul_add (a := k) (b := w) (by omega)
        have hwk_c : w * k = k * w := mul_comm w k
        have hlo_T' : (p - 1 - (w - 2)) / w + gcMinK Lc2 v (p - 1) ≤ T := by
          dsimp only [lo_op] at hlo_le_T; rw [hlo_b_e] at hlo_le_T; rw [hmod_lo.1]; exact hlo_le_T
        have hhi_T' : T ≤ (p - (w - 2) - 1) / w + gcMaxK Lc2 v p := by
          dsimp only [hi_op] at hT_lt_hi; rw [hhi_b_e] at hT_lt_hi; rw [hhi_div]; omega
        rcases h3_const_vs_const1_solve (n := n) (J := j - 2) (K := k - 2) (w := w) (v := v) (sb := w - 2)
            (d_lo := p - 1) (d_hi := p) (T := T) (by omega) hw3 hv4 (by omega) (by omega)
            (by clear * - hwk2 hwk_c hsumb hpqs hq4 hw3; omega)
            (by change p ≤ Lc2.sum + v - 1; omega)
            hlo_T' hhi_T'
            (fun _ => Or.inl (by rw [hmod_lo.2]; omega))
            (fun _ => Or.inl (by rw [hmod_hi.2]; omega))
            (fun _ hmod _ _ _ => by rw [hmod_lo.2] at hmod; omega)
            (fun _ hmod _ _ _ => by rw [hmod_hi.2] at hmod; omega) with
          ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
        have hb_eq' : ((List.replicate 1 1 ++ List.replicate (k - 2) w : List ℕ) : Multiset ℕ) = b1 + (1 ::ₘ b2) := by
          simp only [List.replicate_zero, List.nil_append, Multiset.coe_replicate] at hb_eq
          simp only [← Multiset.coe_add, List.replicate_one, Multiset.coe_singleton, Multiset.coe_replicate]
          rw [hb_eq, Multiset.singleton_add, Multiset.add_cons]
        exact h3_A0_glue_opWB (b2 := 1 ::ₘ b2) (h1 := h - 1) (d1 := d1)
          hh2 hq4 hqp le_rfl hpqs hw3 (by omega) le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
          le_rfl (by clear * - h2h1 hh2; omega) hd1l (by omega) hb_eq' hc_eq (by clear * - hbc_c h2h1 hh2; omega) hbs1 hcs1 hww hvv
          hw1l hw2l hv1l hv2l h31 h32 (Or.inl (by omega)) (Or.inr (Or.inl (Multiset.mem_cons_self 1 b2)))
      · have hv3e : v = 3 := by omega
        subst hv3e
        exact h3_A0_m1_ge2_div_vltq_v3 hh2 hq4 hqp hpqs (by omega) hk3 hj2 hn2 hsumb hsumc hcard
          hpw0 hqw0 hq5 hr1 hpw_add_qw hsb_lo hmod_lo hmod_hi hlo_b_e hhi_b_e hlo_b_w1 hlo_le_T hhi_op_lb
    · by_cases hlo5 : lo_op ≤ p - 5
      · -- p - 2 * h <= lo_op <= p - 5 automatically implies 3 <= h! Run opWB_A!
        set T := if (p - 3 - lo_op) % 2 = 0 then lo_op else lo_op + 1
        have hT_lo : lo_op ≤ T := by dsimp [T]; split_ifs <;> omega
        have hT_hi : T < hi_op := by dsimp [T]; split_ifs <;> omega
        have hT_ge : p + 1 - 2 * h ≤ T := by dsimp [T]; split_ifs <;> omega
        have hT_le : T ≤ p - 5 := by dsimp [T]; split_ifs <;> omega
        have hT_par : (p - 3 - T) % 2 = 0 := by dsimp [T]; split_ifs <;> omega
        set h1 := (p - 3 - T) / 2
        exact hrun_opWB_A h1 (by omega) (by omega) (by omega) (by omega) (by omega)
      · have hlo4 : p - 4 ≤ p / w - 1 + gcMinK Lc2 v (p - 1) := by
          dsimp only [lo_op] at hlo5; rw [hlo_b_e] at hlo5; omega
        exact h3_A0_m1_ge2_div_vltq_hi_lo hh2 hq4 hqp hpqs hw3 hk3 hv3 hj2 hn2 hwv7
          hsumb hsumc hcard hpw0 hqw0 hvltq hr1 hpw_add_qw hlo4

/-- Helper: `B2c` runner extracted from `h3_A0_m1_ge2_nondiv_hi`. -/
private lemma h3_A0_m1_ge2_nondiv_hi_B2c {d h p q s w k v j n d_hi : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (h2h1 : 2 * h + 1 ≤ p) (hd_lt : p < d_hi) (hd_le_ps : d_hi ≤ p + s)
    (hd_not1 : d_hi % w ≠ 1) (hd_not0 : d_hi = p + 1 → p % w ≠ 0)
    (hlo_c_eq : gcMinK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v p =
      gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p)
    (hlo_le_T : p / w + gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p ≤ p - 1 - 2 * h)
    (hhi_c'_ge_T : p - 1 - 2 * h ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v d_hi)
    (hrok : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
        gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v d_hi = p - 1 - 2 * h →
      1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) ≥ 2 ∨
      1 + (d_hi - 1 - gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) ≥ 2)
    (hlok : p / w + gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p = p - 1 - 2 * h →
      1 + (p - 1 - p / w) % (w - 1) ≤ w - 2 ∨
      1 + (p - 1 - gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p) % (v - 1) ≤ v - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set Lc' := List.replicate (n - 1) 1 ++ List.replicate (j - 1) v
  set T := p - 1 - 2 * h
  have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hLc'_s : Lc'.sum + 1 = Lc.sum := by
    simp only [Lc, Lc', List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  by_cases hn3 : 3 ≤ n
  · rcases h3_gc_const1_const1_ge12 (a1 := 1) (b1 := k - 1) (w := w) (a2 := n - 1) (b2 := j - 1) (v := v)
        (d_lo := p) (d_hi := d_hi) (sb := 0) (target := T)
        le_rfl (by omega) hw3 hv3 hwv7 hd_lt (by omega)
        (by change d_hi ≤ Lb.sum + (w - 1) - 1 + 0; omega)
        (by change d_hi ≤ Lc'.sum + (v - 1) - 1; omega)
        (fun _ => by simp only [Nat.sub_zero]; exact hd_not1)
        (fun _ h => by simp only [Nat.sub_zero]; exact hd_not0 h)
        (by simp only [Nat.sub_zero]; rw [hex_p.1, hlo_c_eq]; exact hlo_le_T)
        (by simp only [Nat.sub_zero]; exact hhi_c'_ge_T)
        (by simp only [Nat.sub_zero]; exact hrok)
        (by simp only [Nat.sub_zero]; rw [hex_p.1, hlo_c_eq]; exact hlok) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    apply h2_swap_bc
    exact h3_A0_glue_modeB2 hh2 hq4 hqp hs1 hpqs hv3 hj2 (by omega) hw3 hk2 le_rfl hsumc hsumb (by omega)
      h2h1 hd1l (le_trans hd1h hd_le_ps) hc_eq hb_eq (by omega) hcs1 (by omega) hvv hww
      hv1l hv2l hw1l hw2l (by omega) (by omega)
  · have hn2e : n = 2 := by omega
    subst hn2e
    have hex_c_lo := h3_const1_m1_exact_le (w := v) (k := j) (t := p) hv3 (by omega) (by omega) (by omega)
    have hex_c_hi := h3_const1_m1_exact_le (w := v) (k := j) (t := d_hi) hv3 (by omega) (by omega) (by omega)
    rcases h3_gc_const1_const1_11 (b1 := k - 1) (b2 := j - 1) (w := w) (v := v)
        (d_lo := p) (d_hi := d_hi) (sb := 0) (target := T) hw3 hv3 hwv7 hd_lt (by omega)
        (by rw [show k - 1 + 1 = k by omega]; omega) (by rw [show j - 1 + 1 = j by omega]; omega)
        (by simp only [Nat.sub_zero]; rw [← hex_c_lo.1, hlo_c_eq]; exact hlo_le_T)
        (by simp only [Nat.sub_zero]; rw [← hex_dh.2, ← hex_c_hi.2]; exact hhi_c'_ge_T)
        (fun heq => by
          simp only [Nat.sub_zero] at heq ⊢
          have heq' : p / w + gcMinK Lc v p = T := by rw [← hlo_c_eq, hex_c_lo.1]; exact heq
          rcases hlok heq' with h1 | h2
          · left
            have hdiv := Nat.div_add_mod p w
            have hpred := h3_pred_mul_add (a := w) (b := p / w) (by omega)
            constructor
            · intro hp0
              have hp1 : 1 ≤ p / w := by by_contra h0; have : p / w = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero, hp0] at hdiv; omega
              have hmp := h3_mul_pred_add (a := w - 1) (b := p / w) hp1
              have : p - 1 - p / w = (w - 1) * (p / w - 1) + (w - 2) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
            · intro hpm
              have : p - 1 - p / w = (w - 1) * (p / w) + (w - 2) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · right; left
            rw [← hlo_c_eq, hex_c_lo.1] at h2
            have hdiv := Nat.div_add_mod p v
            have hpred := h3_pred_mul_add (a := v) (b := p / v) (by omega)
            constructor
            · intro hp0
              have hp1 : 1 ≤ p / v := by by_contra h0; have : p / v = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero, hp0] at hdiv; omega
              have hmp := h3_mul_pred_add (a := v - 1) (b := p / v) hp1
              have : p - 1 - p / v = (v - 1) * (p / v - 1) + (v - 2) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h2; omega
            · intro hpm
              have : p - 1 - p / v = (v - 1) * (p / v) + (v - 2) := by omega
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h2; omega)
        (fun heq => by
          simp only [Nat.sub_zero] at heq ⊢
          have heq' : gcMaxK Lb w d_hi + gcMaxK Lc' v d_hi = T := by rw [hex_dh.2, hex_c_hi.2]; exact heq
          rcases hrok heq' with h1 | h2
          · left
            rw [hex_dh.2] at h1
            have hdiv := Nat.div_add_mod d_hi w
            have hpred := h3_pred_mul_add (a := w) (b := d_hi / w) (by omega)
            constructor
            · exact hd_not1
            · intro hd2
              have hq : (d_hi - 2) / w + 1 = d_hi / w + 1 := by
                rw [show d_hi - 2 = w * (d_hi / w) by omega, Nat.mul_div_right _ (by omega)]
              rw [hq] at h1
              have : d_hi - 1 - (d_hi / w + 1) = (w - 1) * (d_hi / w) := by omega
              rw [this, Nat.mul_mod_right] at h1; omega
          · right; left
            rw [hex_c_hi.2] at h2
            have hdiv := Nat.div_add_mod d_hi v
            have hpred := h3_pred_mul_add (a := v) (b := d_hi / v) (by omega)
            constructor
            · intro hd1
              have hq1 : 1 ≤ d_hi / v := by by_contra h0; have : d_hi / v = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero, hd1] at hdiv; omega
              have hmul := h3_mul_pred_add (a := v) (b := d_hi / v) hq1
              have h0 : (v - 1) / v = 0 := Nat.div_eq_of_lt (by omega)
              have hq : (d_hi - 2) / v + 1 = d_hi / v := by
                rw [show d_hi - 2 = v * (d_hi / v - 1) + (v - 1) by omega, Nat.mul_add_div (by omega), h0]; omega
              rw [hq] at h2
              have : d_hi - 1 - d_hi / v = (v - 1) * (d_hi / v) := by omega
              rw [this, Nat.mul_mod_right] at h2; omega
            · intro hd2
              have hq : (d_hi - 2) / v + 1 = d_hi / v + 1 := by
                rw [show d_hi - 2 = v * (d_hi / v) by omega, Nat.mul_div_right _ (by omega)]
              rw [hq] at h2
              have : d_hi - 1 - (d_hi / v + 1) = (v - 1) * (d_hi / v) := by omega
              rw [this, Nat.mul_mod_right] at h2; omega) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    apply h2_swap_bc
    exact h3_A0_glue_modeB2 hh2 hq4 hqp hs1 hpqs hv3 hj2 (by omega) hw3 hk2 le_rfl hsumc hsumb (by omega)
      h2h1 hd1l (le_trans hd1h hd_le_ps) hc_eq hb_eq (by omega) hcs1 (by omega) hvv hww
      hv1l hv2l hw1l hw2l (by omega) (by omega)

/-- Helper: `4 ≤ v` (`B2b`) fallback extracted from `h3_A0_m1_ge2_nondiv_hi`. -/
private lemma h3_A0_m1_ge2_nondiv_hi_B2b {d h p q s w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv4 : 4 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hnondiv : ¬ (s = 1 ∧ p % w = 0))
    (hhi_le : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) + 2 * h ≤ p + 1)
    (hhi_not_A : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) + 2 * h = p + 1 →
      (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
       1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) < 2 ∧
       1 + (d_hi - 1 - gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) < 2))
    (hB2c_ok : ¬ ((let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v d_hi = p - 1 - 2 * h →
        1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) ≥ 2 ∨
        1 + (d_hi - 1 - gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) ≥ 2) ∧
      (p / w + gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p = p - 1 - 2 * h →
        1 + (p - 1 - p / w) % (w - 1) ≤ w - 2 ∨
        1 + (p - 1 - gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p) % (v - 1) ≤ v - 2)))
    (hhi_ps_ge : p ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + s) +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v (p + s) + 2 * h)
    (hkb_eq : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (if (p + s) % w = 1 then p + s - 1 else p + s) =
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + s))
    (hlo_le_T : p / w + gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p ≤ p - 1 - 2 * h)
    (h2h1 : 2 * h + 1 ≤ p) (hd_lt : p < if (p + s) % w = 1 then p + s - 1 else p + s)
    (hd_le_ps : (if (p + s) % w = 1 then p + s - 1 else p + s) ≤ p + s) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv3 : 3 ≤ v := by omega
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
  set T := p - 1 - 2 * h
  dsimp only at hhi_le hhi_not_A hB2c_ok
  change gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h ≤ p + 1 at hhi_le
  change gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h = p + 1 →
    1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) < 2 ∧
    1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) < 2 at hhi_not_A
  change p ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) + 2 * h at hhi_ps_ge
  change gcMaxK Lb w d_hi = gcMaxK Lb w (p + s) at hkb_eq
  change p / w + gcMinK Lc v p ≤ T at hlo_le_T
  change p < d_hi at hd_lt
  change d_hi ≤ p + s at hd_le_ps
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hex_ps := h3_const1_m1_exact_le (w := w) (k := k) (t := p + s) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  change gcMinK Lb w (p + s) = (p + s) / w ∧ gcMaxK Lb w (p + s) = (p + s - 2) / w + 1 at hex_ps
  change gcMinK Lb w d_hi = d_hi / w ∧ gcMaxK Lb w d_hi = (d_hi - 2) / w + 1 at hex_dh
  have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := v) (t := p) hn2 hv3 (by omega)
    (by change p ≤ Lc.sum + (v - 1) - 1; omega)
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v p at hpt_c
  have hc_mono : gcMaxK Lc v p ≤ gcMaxK Lc v d_hi := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega) (by omega)
  have hhi_B2 : T ≤ (p + s - 1) / w + gcMaxK Lc v (p + s) := by
    have : (p + s - 2) / w ≤ (p + s - 1) / w := Nat.div_le_div_right (by omega)
    rw [hex_ps.2] at hhi_ps_ge; omega
  have hwk := h3_pred_mul_add (a := k) (b := w) (by omega)
  have hwk_c : w * k = k * w := mul_comm w k
  have hdiv0_w1_ge2 : ∀ t, 2 ≤ t → t % w = 0 → 1 + (t - 1 - ((t - 2) / w + 1)) % (w - 1) ≥ 2 := by
    intro t ht2 ht0
    have hle : t / w ≤ (t - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by omega : t ≤ t - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    by_contra hlt
    have hend := (h3_const1_m1_v1_end hw3 ht2 hle le_rfl).1 (by omega)
    rcases hend.2 with h | h <;> omega
  rcases h3_const_vs_const1_solve (n := n) (J := j - 1) (K := k - 1) (w := w) (v := v) (sb := 0)
      (d_lo := p) (d_hi := p + s) (T := T) (by omega) hw3 hv4 (by omega) (by omega)
      (by clear * - hwk hwk_c hsumb hpqs hq4 hw3; omega)
      (by change p + s ≤ Lc.sum + v - 1; omega)
      (by simp only [Nat.sub_zero]; exact hlo_le_T) (by simp only [Nat.sub_zero]; exact hhi_B2)
      (fun heq => by
        simp only [Nat.sub_zero] at heq ⊢
        change T = p / w + gcMinK Lc v p at heq
        by_contra hbad; push Not at hbad
        change p % w = 0 ∧ maxSum Lc (gcMinK Lc v p) + (v - 1) ≤ p at hbad
        have hp0 : p % w = 0 := hbad.1
        have hlo_eq : p / w + gcMinK Lc v p = T := heq.symm
        have hs2 : 2 ≤ s := by by_contra hlt; exact hnondiv ⟨by omega, hp0⟩
        have hhi_lb2 : p / w + 1 ≤ gcMaxK Lb w d_hi := by
          rw [hkb_eq, hex_ps.2]
          exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
        have hhi_c1 : gcMaxK Lc v d_hi = gcMinK Lc v p + 1 := by omega
        have hgc := h3_const1_m2_gap1 (p := p) (q := d - d_hi) (s := d_hi - p) (w := v) (k := j) (m := n)
          (by omega) (by omega) (by omega) (by omega) hv3 hj2 hn2 hsumc
        rw [show p + (d_hi - p) = d_hi by omega] at hgc
        change gcMinK Lc v p + 1 ≤ gcMaxK Lc v d_hi ∧
          (gcMaxK Lc v d_hi = gcMinK Lc v p + 1 →
            n = 2 ∧ 1 ≤ gcMinK Lc v p ∧ gcMinK Lc v p ≤ j ∧
            v * gcMinK Lc v p ≤ p ∧ d_hi ≤ v * gcMinK Lc v p + 2) at hgc
        rcases hgc.2 hhi_c1 with ⟨hn2e, hkcm1, _, hvk_le, hdh_ub⟩
        have hmx_p : maxSum Lc (gcMinK Lc v p) = v * gcMinK Lc v p := by
          have hle : gcMinK Lc v p ≤ j - 1 := by
            by_contra hgt; push Not at hgt
            have : v * j ≤ v * gcMinK Lc v p := Nat.mul_le_mul_left v (by omega)
            clear * - this hvk_le hsumc hpqs hn2e hq4 hs1; omega
          rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p) (by omega), if_pos hle, mul_comm]
        clear * - hmx_p hbad hdh_ub hd_lt hv4; omega)
      (fun heq => by
        simp only [Nat.sub_zero] at heq ⊢
        change T = (p + s - 1) / w + gcMaxK Lc v (p + s) at heq
        by_contra hbad; push Not at hbad
        have hps0 : (p + s) % w = 0 := hbad.1
        have hdh_e : d_hi = p + s := by dsimp [d_hi]; rw [if_neg (by omega)]
        have hdiv := Nat.div_add_mod (p + s) w
        have hq1 : 1 ≤ (p + s) / w := by
          by_contra h0; have : (p + s) / w = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero, hps0] at hdiv; omega
        have hmul := h3_mul_pred_add (a := w) (b := (p + s) / w) hq1
        have h0a : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
        have h0b : (w - 2) / w = 0 := Nat.div_eq_of_lt (by omega)
        have hA : (p + s - 1) / w = (p + s) / w - 1 := by
          rw [show p + s - 1 = w * ((p + s) / w - 1) + (w - 1) by omega, Nat.mul_add_div (by omega), h0a, add_zero]
        have hB : (p + s - 2) / w + 1 = (p + s) / w := by
          rw [show p + s - 2 = w * ((p + s) / w - 1) + (w - 2) by omega, Nat.mul_add_div (by omega), h0b]; omega
        have hhi_ps_0 : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) + 2 * h = p := by
          rw [hex_ps.2] at hhi_ps_ge ⊢; rw [hA] at heq; rw [hB] at hhi_ps_ge ⊢; clear * - heq hhi_ps_ge hq1 h2h1; omega
        have hrt_b_ge2 : 1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 := by
          rw [hdh_e, hex_ps.2]; exact hdiv0_w1_ge2 (p + s) (by omega) hps0
        have hB2c_left_fail : p / w + gcMinK Lc v p = T ∧
            1 + (p - 1 - p / w) % (w - 1) > w - 2 ∧ 1 + (p - 1 - gcMinK Lc v p) % (v - 1) > v - 2 := by
          by_contra hno; apply hB2c_ok
          exact ⟨fun _ => Or.inl hrt_b_ge2, fun hlo' => by by_contra hlt; push Not at hlt; exact hno ⟨hlo', by omega, by omega⟩⟩
        have hdiv_p := Nat.div_add_mod p w; have hmod_p := Nat.mod_lt p (by omega : 0 < w)
        have hgt_div : p / w < (p + s) / w := by
          by_contra hle; have : w * ((p + s) / w) ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega); omega
        rw [hex_ps.2, hB] at hhi_ps_0; omega)
      (fun hor hpm _ _ hrem => by
        simp only [Nat.sub_zero] at hpm hrem
        have hlo_eq : p / w + gcMinK Lc v p = T := by
          rcases hor with hs1e | hTeq
          · have hs1' : s = 1 := by omega
            have hdiv_p := Nat.div_add_mod p w
            have hmul_p : w * (p / w + 1) = w * (p / w) + w := by ring
            have hp1_mul : p + 1 = w * (p / w + 1) := by omega
            have hps0 : (p + s) % w = 0 := by rw [hs1', hp1_mul, Nat.mul_mod_right]
            have hdh_e : d_hi = p + s := by dsimp [d_hi]; rw [if_neg (by omega)]
            have hrt_b : 1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 := by
              rw [hdh_e, hex_ps.2]; exact hdiv0_w1_ge2 (p + s) (by omega) hps0
            by_contra hne; apply hB2c_ok; exact ⟨fun _ => Or.inl hrt_b, fun h => absurd h hne⟩
          · simp only [Nat.sub_zero] at hTeq
            change T = p / w + gcMinK Lc v p at hTeq; exact hTeq.symm
        have hdiv_p := Nat.div_add_mod p w
        have h0b : (w - 2) / w = 0 := Nat.div_eq_of_lt (by omega)
        have hhi_lb2 : p / w + 1 ≤ gcMaxK Lb w d_hi := by
          rw [hkb_eq, hex_ps.2]
          have h1 : w * (p / w) + (w - 2) ≤ p + s - 2 := by omega
          have h2 : (w * (p / w) + (w - 2)) / w = p / w := by rw [Nat.mul_add_div (by omega), h0b, add_zero]
          have := Nat.div_le_div_right (c := w) h1; omega
        have hhi_dh_2 : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi = T + 2 := by omega
        have hhi_c1 : gcMaxK Lc v d_hi = gcMinK Lc v p + 1 := by omega
        have hgc := h3_const1_m2_gap1 (p := p) (q := d - d_hi) (s := d_hi - p) (w := v) (k := j) (m := n)
          (by omega) (by omega) (by omega) (by omega) hv3 hj2 hn2 hsumc
        rw [show p + (d_hi - p) = d_hi by omega] at hgc
        change gcMinK Lc v p + 1 ≤ gcMaxK Lc v d_hi ∧
          (gcMaxK Lc v d_hi = gcMinK Lc v p + 1 →
            n = 2 ∧ 1 ≤ gcMinK Lc v p ∧ gcMinK Lc v p ≤ j ∧
            v * gcMinK Lc v p ≤ p ∧ d_hi ≤ v * gcMinK Lc v p + 2) at hgc
        rcases hgc.2 hhi_c1 with ⟨hn2e, hkcm1, _, hvk_le, hdh_ub⟩
        have hrem' : (p - 1 - gcMinK Lc v p) % (v - 1) = v - 2 := by
          rw [show T - p / w = gcMinK Lc v p by clear * - hlo_eq; omega] at hrem; exact hrem
        have hpred := h3_pred_mul_add (a := v) (b := gcMinK Lc v p) (by omega)
        by_cases hp1 : p = v * gcMinK Lc v p + 1
        · rw [show p - 1 - gcMinK Lc v p = (v - 1) * gcMinK Lc v p by clear * - hp1 hpred; omega, Nat.mul_mod_right] at hrem'; omega
        · have hp0 : p = v * gcMinK Lc v p := by clear * - hvk_le hdh_ub hd_lt hp1; omega
          have hmul_p : w * (p / w + 1) = w * (p / w) + w := by ring
          have hp1_mul : p + 1 = w * (p / w + 1) := by omega
          have hdh_p1 : d_hi = p + 1 := by
            by_cases hs1e : s = 1
            · dsimp [d_hi]; rw [hs1e, if_neg (by rw [hp1_mul, Nat.mul_mod_right]; omega)]
            · by_cases hs2e : s = 2
              · have hps1 : (p + s) % w = 1 := by
                  rw [hs2e, show p + 2 = w * (p / w + 1) + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                dsimp [d_hi]; rw [if_pos hps1, hs2e]; omega
              · exfalso
                have hs3 : 3 ≤ s := by omega
                by_cases hps1 : (p + s) % w = 1
                · have hs3e : s = 3 := by dsimp [d_hi] at hdh_ub; rw [if_pos hps1] at hdh_ub; omega
                  rw [hs3e, show p + 3 = w * (p / w + 1) + 2 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hps1; omega
                · dsimp [d_hi] at hdh_ub; rw [if_neg hps1] at hdh_ub; omega
          have hhi_dh : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h = p + 1 := by omega
          have hrb := (hhi_not_A hhi_dh).1
          have hdh0 : d_hi % w = 0 := by rw [hdh_p1, hp1_mul, Nat.mul_mod_right]
          have hge2 := hdiv0_w1_ge2 d_hi (by omega) hdh0
          rw [hex_dh.2] at hrb; omega)
      (fun hor hps1 _ _ _ => by
        simp only [Nat.sub_zero] at hor hps1
        rcases hor with hs1e | hTeq
        · apply hnondiv; refine ⟨by omega, ?_⟩
          have hmod_p := Nat.mod_lt p (by omega : 0 < w)
          have h1 : (p + 1) % w = (p % w + 1 % w) % w := Nat.add_mod _ _ _
          rw [Nat.mod_eq_of_lt (by omega : 1 < w), show p + 1 = p + s by omega, hps1] at h1
          by_cases hpm : p % w = w - 1
          · rw [hpm, show w - 1 + 1 = w by omega, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega : p % w + 1 < w)] at h1; omega
        · change T = (p + s - 1) / w + gcMaxK Lc v (p + s) at hTeq
          have hdiv := Nat.div_add_mod (p + s) w
          have hq1 : 1 ≤ (p + s) / w := by
            by_contra h0; have : (p + s) / w = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, mul_zero, hps1] at hdiv; omega
          have hmul := h3_mul_pred_add (a := w) (b := (p + s) / w) hq1
          have h0a : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
          have hA : (p + s - 1) / w = (p + s) / w := by
            rw [show p + s - 1 = w * ((p + s) / w) by omega, Nat.mul_div_right _ (by omega)]
          have hB : (p + s - 2) / w + 1 = (p + s) / w := by
            rw [show p + s - 2 = w * ((p + s) / w - 1) + (w - 1) by omega, Nat.mul_add_div (by omega), h0a]; omega
          rw [hex_ps.2, hB] at hhi_ps_ge; rw [hA] at hTeq; clear * - hhi_ps_ge hTeq h2h1; omega) with
    ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
  exact h3_A0_glue_modeB2 hh2 hq4 hqp hs1 hpqs hw3 hk2 le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
    h2h1 hd1l hd1h (by simpa using hb_eq) hc_eq hbc_c (by omega) hcs1 hww hvv
    hw1l hw2l hv1l hv2l h31 h32

/-- Helper: `v = 3` contradiction extracted from `h3_A0_m1_ge2_nondiv_hi`. -/
private lemma h3_A0_m1_ge2_nondiv_hi_v3_absurd {d h p q s w k j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw4 : 4 ≤ w) (hk2 : 2 ≤ k) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n)
    (hsumb : w * k + 1 = d) (hsumc : 3 * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hnondiv : ¬ (s = 1 ∧ p % w = 0))
    (hhi_le : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 d_hi) + 2 * h ≤ p + 1)
    (hhi_not_A : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 d_hi) + 2 * h = p + 1 →
      (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
       1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) < 2 ∧
       1 + (d_hi - 1 - gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 d_hi) % 2 < 2))
    (hB2c_ok : ¬ ((let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) 3) 3 d_hi = p - 1 - 2 * h →
        1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) ≥ 2 ∨
        1 + (d_hi - 1 - gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) 3) 3 d_hi) % 2 ≥ 2) ∧
      (p / w + gcMinK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 p = p - 1 - 2 * h →
        1 + (p - 1 - p / w) % (w - 1) ≤ w - 2 ∨
        1 + (p - 1 - gcMinK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 p) % 2 ≤ 1)))
    (hhi_ps_ge : p ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + s) +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 (p + s) + 2 * h)
    (hkb_eq : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (if (p + s) % w = 1 then p + s - 1 else p + s) =
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + s))
    (hhi_c'_ge : gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) 3) 3 (p + s) ≤
      gcMaxK (List.replicate (n - 1) 1 ++ List.replicate (j - 1) 3) 3 (if (p + s) % w = 1 then p + s - 1 else p + s) + 1)
    (h2h1 : 2 * h + 1 ≤ p) (hd_lt : p < if (p + s) % w = 1 then p + s - 1 else p + s)
    (hd_le_ps : (if (p + s) % w = 1 then p + s - 1 else p + s) ≤ p + s)
    (hd_not1 : (if (p + s) % w = 1 then p + s - 1 else p + s) % w ≠ 1) :
    False := by
  have hw3 : 3 ≤ w := by omega
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) 3
  set Lc' := List.replicate (n - 1) 1 ++ List.replicate (j - 1) 3
  set d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
  set T := p - 1 - 2 * h
  dsimp only at hhi_le hhi_not_A hB2c_ok
  change gcMaxK Lb w d_hi + gcMaxK Lc 3 d_hi + 2 * h ≤ p + 1 at hhi_le
  change gcMaxK Lb w d_hi + gcMaxK Lc 3 d_hi + 2 * h = p + 1 →
    1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) < 2 ∧
    1 + (d_hi - 1 - gcMaxK Lc 3 d_hi) % 2 < 2 at hhi_not_A
  change p ≤ gcMaxK Lb w (p + s) + gcMaxK Lc 3 (p + s) + 2 * h at hhi_ps_ge
  change gcMaxK Lb w d_hi = gcMaxK Lb w (p + s) at hkb_eq
  change gcMaxK Lc 3 (p + s) ≤ gcMaxK Lc' 3 d_hi + 1 at hhi_c'_ge
  change p < d_hi at hd_lt
  change d_hi ≤ p + s at hd_le_ps
  change d_hi % w ≠ 1 at hd_not1
  have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hLc_s : Lc.sum + 3 = d := h3_const1_sum_add_w (by omega) hsumc
  have hex_ps := h3_const1_m1_exact_le (w := w) (k := k) (t := p + s) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  change gcMinK Lb w (p + s) = (p + s) / w ∧ gcMaxK Lb w (p + s) = (p + s - 2) / w + 1 at hex_ps
  change gcMinK Lb w d_hi = d_hi / w ∧ gcMaxK Lb w d_hi = (d_hi - 2) / w + 1 at hex_dh
  have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := 3) (t := p) hn2 le_rfl (by omega)
    (by change p ≤ Lc.sum + (3 - 1) - 1; omega)
  change gcMinK Lc 3 p + 1 ≤ gcMaxK Lc 3 p at hpt_c
  have hc_mono : gcMaxK Lc 3 p ≤ gcMaxK Lc 3 d_hi := gcMaxK_mono (L := Lc) (w := 3) (by omega) (by omega) (by omega) (by omega)
  have hB2c_rt : gcMaxK Lb w d_hi + gcMaxK Lc' 3 d_hi = T →
      1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 ∨ 1 + (d_hi - 1 - gcMaxK Lc' 3 d_hi) % 2 ≥ 2 := by
    intro heq
    by_contra hbad; push Not at hbad
    have hrb : (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) = 0 := by omega
    have hrc : (d_hi - 1 - gcMaxK Lc' 3 d_hi) % 2 = 0 := by omega
    have hdh2 : d_hi % w = 2 := by
      rw [hex_dh.2] at hrb
      have hle : d_hi / w ≤ (d_hi - 2) / w + 1 :=
        le_trans (Nat.div_le_div_right (by omega : d_hi ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
      rcases (h3_const1_m1_v1_end hw3 (by omega) hle le_rfl).1 hrb |>.2 with h1 | h2
      · exact absurd h1 hd_not1
      · exact h2
    have hdh_e : d_hi = p + s := by
      dsimp only [d_hi] at hdh2 ⊢; split_ifs at hdh2 ⊢ with h1
      · exfalso; have := Nat.div_add_mod (p + s) w
        rw [show p + s - 1 = w * ((p + s) / w) by omega, Nat.mul_mod_right] at hdh2; omega
      · rfl
    rw [hdh_e] at heq hrc hdh2 hhi_c'_ge
    have hhi_ps0 : gcMaxK Lb w (p + s) + gcMaxK Lc 3 (p + s) + 2 * h = p := by omega
    have hdrop : gcMaxK Lc' 3 (p + s) + 1 = gcMaxK Lc 3 (p + s) := by omega
    have hq3_1 := h3_A0_ge2_b2_rt_forces_q1 hq4 hs1 hpqs le_rfl hj2 hn2 hsumc hdrop hrc
    have hlo_q : q / w + gcMinK Lc 3 q = q - 2 := by
      have h1 := h3_hi_p_add_lo_q (h := h) hpqs hLb_s hLc_s (by simp only [Lb, Lc, List.length_append, List.length_replicate]; clear * - hcard hk2 hj2; omega) (by clear * - hLb_s hpqs hq4 hs1 hw3 hqp; omega) (by clear * - hLc_s hpqs hq4 hs1 hqp; omega)
      have h2 := h3_const1_m1_exact_le (w := w) (k := k) (t := q) hw3 (by omega) (by omega) (by omega)
      rw [h2.1] at h1; clear * - h1 hhi_ps0 hq4 hqp hh2; omega
    have hqc := h3_A0_ge2_gcMinK_q1 hq4 hs1 hpqs le_rfl hj2 hsumc hq3_1.1 hq3_1.2
    rw [hqc] at hlo_q
    have hdw := Nat.mul_div_le q w
    have h4w : 4 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw4
    have hq4e : q = 4 ∧ w = 4 := by
      have hqle4 : q ≤ 4 := by clear * - hlo_q hdw h4w hq4; omega
      have : q = 4 := by clear * - hq4 hqle4; omega
      subst this; have : 4 / w = 1 := by clear * - hlo_q; omega
      have : w ≤ 4 := by by_contra hgt; have := Nat.div_eq_of_lt (by omega : 4 < w); omega
      clear * - this hw4; omega
    rcases hq4e with ⟨rfl, rfl⟩
    have hmod1 : (p + s + 4) % 4 = 1 := by
      rw [show p + s + 4 = 4 * k + 1 by clear * - hsumb hpqs; omega, Nat.mul_add_mod]
    have hmod2 : (p + s + 4) % 4 = (p + s) % 4 := by rw [Nat.add_mod_right]
    clear * - hmod1 hmod2 hdh2; omega
  have hB2c_lt : p / w + gcMinK Lc 3 p = T ∧
      (p - 1 - p / w) % (w - 1) = w - 2 ∧ (p - 1 - gcMinK Lc 3 p) % 2 = 1 := by
    by_contra hno; apply hB2c_ok
    exact ⟨hB2c_rt, fun hlo' => by
      by_contra hlt; push Not at hlt
      have hmlt := Nat.mod_lt (p - 1 - p / w) (by omega : 0 < w - 1)
      exact hno ⟨hlo', by clear * - hlt hmlt hw4; omega, by clear * - hlt; omega⟩⟩
  have hpw_0m : p % w = 0 ∨ p % w = w - 1 := by
    have hle : p / w ≤ (p - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by omega : p ≤ p - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    exact (h3_const1_m1_v1_end hw3 (by omega) le_rfl hle).2 hB2c_lt.2.1 |>.2
  have hhi_b_ge : p / w + 1 ≤ gcMaxK Lb w (p + s) := by
    rw [hex_ps.2]
    rcases hpw_0m with hp0 | hpm
    · have hs2 : 2 ≤ s := by by_contra hlt; exact hnondiv ⟨by omega, hp0⟩
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    · have hdiv := Nat.div_add_mod p w
      have h0b : (w - 2) / w = 0 := Nat.div_eq_of_lt (by omega)
      have h1 : w * (p / w) + (w - 2) ≤ p + s - 2 := by omega
      have h2 : (w * (p / w) + (w - 2)) / w = p / w := by rw [Nat.mul_add_div (by omega), h0b, add_zero]
      have := Nat.div_le_div_right (c := w) h1; omega
  have hhi_dh_2 : gcMaxK Lb w d_hi + gcMaxK Lc 3 d_hi = T + 2 := by omega
  have hhi_c1 : gcMaxK Lc 3 d_hi = gcMinK Lc 3 p + 1 := by omega
  have hgc := h3_const1_m2_gap1 (p := p) (q := d - d_hi) (s := d_hi - p) (w := 3) (k := j) (m := n)
    (by omega) (by omega) (by omega) (by omega) le_rfl hj2 hn2 hsumc
  rw [show p + (d_hi - p) = d_hi by omega] at hgc
  change gcMinK Lc 3 p + 1 ≤ gcMaxK Lc 3 d_hi ∧
    (gcMaxK Lc 3 d_hi = gcMinK Lc 3 p + 1 →
      n = 2 ∧ 1 ≤ gcMinK Lc 3 p ∧ gcMinK Lc 3 p ≤ j ∧
      3 * gcMinK Lc 3 p ≤ p ∧ d_hi ≤ 3 * gcMinK Lc 3 p + 2) at hgc
  rcases hgc.2 hhi_c1 with ⟨hn2e, _, _, hvk_le, hdh_ub⟩
  have hp_3 : p = 3 * gcMinK Lc 3 p := by
    have hpar := hB2c_lt.2.2; clear * - hpar hvk_le hdh_ub hd_lt; omega
  have hdh_e : d_hi = p + s := by
    by_contra hne
    have h1 : (p + s) % w = 1 := by dsimp [d_hi] at hne; split_ifs at hne with h; exact h; exact absurd rfl hne
    have hdh_eq1 : d_hi = p + s - 1 := by dsimp [d_hi]; rw [if_pos h1]
    have hhi_A_e : gcMaxK Lb w d_hi + gcMaxK Lc 3 d_hi + 2 * h = p + 1 := by omega
    have hrb := (hhi_not_A hhi_A_e).1
    have hdiv_ps := Nat.div_add_mod (p + s) w
    have hdh0 : d_hi % w = 0 := by rw [hdh_eq1, show p + s - 1 = w * ((p + s) / w) by omega, Nat.mul_mod_right]
    rw [hex_dh.2] at hrb
    have hle : d_hi / w ≤ (d_hi - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by omega : d_hi ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    have hend := (h3_const1_m1_v1_end hw3 (by omega) hle le_rfl).1 (by omega)
    rcases hend.2 with h | h <;> omega
  have hhi_A_e : gcMaxK Lb w d_hi + gcMaxK Lc 3 d_hi + 2 * h = p + 1 := by omega
  have hrt_both := hhi_not_A hhi_A_e
  rw [hdh_e] at hrt_both hhi_c1 hdh_ub
  have hrc1 : (p + s - 1 - (gcMinK Lc 3 p + 1)) % 2 = 0 := by rw [← hhi_c1]; omega
  have hs2e : s = 2 := by omega
  have hdiv := Nat.div_add_mod p w
  rcases hpw_0m with hp0 | hpm
  · have hlo_q : q / w + gcMinK Lc 3 q = q - 3 := by
      have h1 := h3_hi_p_add_lo_q (h := h) hpqs hLb_s hLc_s (by simp only [Lb, Lc, List.length_append, List.length_replicate]; clear * - hcard hk2 hj2; omega) (by clear * - hLb_s hpqs hq4 hs1 hw3 hqp; omega) (by clear * - hLc_s hpqs hq4 hs1 hqp; omega)
      have h2 := h3_const1_m1_exact_le (w := w) (k := k) (t := q) hw3 (by omega) (by omega) (by omega)
      rw [h2.1] at h1; rw [hdh_e] at hhi_A_e; clear * - h1 hhi_A_e hq4 hqp hh2; omega
    have hq3 : q % 3 = 0 := by
      have : q = 3 * (j - gcMinK Lc 3 p) := by clear * - hsumc hpqs hp_3 hn2e hs2e; omega
      rw [this, Nat.mul_mod_right]
    have hqc_e : gcMinK Lc 3 q = q / 3 := by
      have hsp := gcMinK_spec (L := Lc) (w := 3) (t := q) (by clear * - hLc_s hpqs hq4 hs1 hqp; omega)
      have hle : q / 3 ≤ j - 1 := by clear * - hsumc hpqs hp_3 hn2e hs2e hq4 hqp; omega
      have hA : gcMinK Lc 3 q ≤ q / 3 := by
        by_contra hgt; push Not at hgt; have hlt := hsp.2.2 (q / 3) hgt
        rw [sh_const1_list_maxSum n (j - 1) 3 (q / 3) (by clear * - hle; omega), if_pos hle] at hlt
        clear * - hlt hq3; omega
      have hB : q / 3 ≤ gcMinK Lc 3 q := by
        by_contra hlt; have hge := hsp.2.1
        rw [sh_const1_list_maxSum n (j - 1) 3 (gcMinK Lc 3 q) (by clear * - hlt hle; omega), if_pos (by clear * - hlt hle; omega)] at hge
        clear * - hge hq3 hlt; omega
      clear * - hA hB; omega
    rw [hqc_e] at hlo_q
    have hdw := Nat.mul_div_le q w
    have h4w : 4 * (q / w) ≤ w * (q / w) := Nat.mul_le_mul_right _ hw4
    have hq6 : q = 6 := by clear * - hlo_q hdw h4w hq3 hq4; omega
    subst hq6
    have hqw_m : 6 % w = w - 1 := by
      have h1 : (p + 8) % w = 1 := by rw [show p + 8 = w * k + 1 by clear * - hsumb hpqs hs2e; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hw4; omega)]
      have h2 : (p + 8) % w = (p % w + 8 % w) % w := Nat.add_mod _ _ _
      rw [h1, hp0, zero_add, Nat.mod_mod] at h2
      have h3 : (6 + 2) % w = (6 % w + 2 % w) % w := Nat.add_mod _ _ _
      rw [show (6 + 2 : ℕ) = 8 from rfl, Nat.mod_eq_of_lt (by clear * - hw4; omega : 2 < w)] at h3
      have hlt6 := Nat.mod_lt 6 (by clear * - hw4; omega : 0 < w)
      by_cases h6m : 6 % w = w - 1
      · exact h6m
      · by_cases h6m2 : 6 % w = w - 2
        · rw [h6m2, show w - 2 + 2 = w by clear * - hw4; omega, Nat.mod_self] at h3; clear * - h2 h3; omega
        · rw [Nat.mod_eq_of_lt (by clear * - hlt6 h6m h6m2 hw4; omega : 6 % w + 2 < w)] at h3; clear * - h2 h3; omega
    have hw7 : w = 7 := by
      by_cases hw7' : 7 ≤ w
      · have : 6 % w = 6 := Nat.mod_eq_of_lt (by clear * - hw7'; omega); clear * - this hqw_m hw7'; omega
      · clear * - hqw_m hw4 hw7'; interval_cases w <;> omega
    subst hw7; clear * - hlo_q; omega
  · have hmul_p : w * (p / w + 1) = w * (p / w) + w := by ring
    have hp1_mul : p + 1 = w * (p / w + 1) := by omega
    have h1 : (p + 2) % w = 1 := by
      rw [show p + 2 = w * (p / w + 1) + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [← hs2e] at h1; exact hd_not1 (by rw [hdh_e]; exact h1)

/-- Helper: `A0_m1_ge2` `nondiv` (`¬ (s = 1 ∧ p % w = 0)`) branch when `hi_A + 2 * h ≤ p + 1`. -/
private lemma h3_A0_m1_ge2_nondiv_hi {d h p q s w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hnondiv : ¬ (s = 1 ∧ p % w = 0))
    (hhi_le : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) + 2 * h ≤ p + 1)
    (hhi_not_A : (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
      gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) + 2 * h = p + 1 →
      (let d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
       1 + (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) < 2 ∧
       1 + (d_hi - 1 - gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) < 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set Lc' := List.replicate (n - 1) 1 ++ List.replicate (j - 1) v
  set d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
  dsimp only at hhi_le hhi_not_A
  change gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h ≤ p + 1 at hhi_le
  change gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h = p + 1 →
    1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) < 2 ∧
    1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) < 2 at hhi_not_A
  have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hLc'_s : Lc'.sum + 1 = Lc.sum := by
    simp only [Lc, Lc', List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
  have hlen : Lc.length = n + (j - 1) := by simp [Lc]
  have hlen' : Lc'.length = n - 1 + (j - 1) := by simp [Lc']
  have hd_lt : p < d_hi := by
    dsimp [d_hi]; split_ifs with h1
    · by_cases hs1e : s = 1
      · exfalso; apply hnondiv; refine ⟨hs1e, ?_⟩
        rw [hs1e] at h1; have hmod := Nat.mod_lt p (by omega : 0 < w)
        have h2 : (p + 1) % w = (p % w + 1 % w) % w := Nat.add_mod _ _ _
        rw [Nat.mod_eq_of_lt (by omega : 1 < w)] at h2
        by_cases hpm : p % w = w - 1
        · rw [hpm, show w - 1 + 1 = w by omega, Nat.mod_self] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega : p % w + 1 < w)] at h2; omega
      · omega
    · omega
  have hd_le_ps : d_hi ≤ p + s := by dsimp [d_hi]; split_ifs <;> omega
  have hd_not1 : d_hi % w ≠ 1 := by
    dsimp [d_hi]; split_ifs with h1
    · have hdiv := Nat.div_add_mod (p + s) w
      rw [show p + s - 1 = w * ((p + s) / w) by omega, Nat.mul_mod_right]; omega
    · exact h1
  have hd_not0 : d_hi = p + 1 → p % w ≠ 0 := by
    intro heq hp0
    dsimp [d_hi] at heq; split_ifs at heq with h1
    · have hdiv := Nat.div_add_mod p w
      have h2 : (p + s) % w = 2 := by
        rw [show p + s = w * (p / w) + 2 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact hnondiv ⟨by omega, hp0⟩
  have hhi_ps_ge : p ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) + 2 * h := by
    have hraw := h3_hi_p_ge_sub_2h (sh_const1_list_pairwise 1 (k - 1) w (by omega))
      (sh_const1_list_pairwise n (j - 1) v (by omega))
      (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
      (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega)
      hw3 hv3 hh2 hq4 hqp hs1 hpqs hLb_s hLc_s (by simp only [List.length_append, List.length_replicate]; omega)
    change p - 2 * h ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) at hraw; omega
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  have hex_ps := h3_const1_m1_exact_le (w := w) (k := k) (t := p + s) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  change gcMinK Lb w p = p / w ∧ gcMaxK Lb w p = (p - 2) / w + 1 at hex_p
  change gcMinK Lb w (p + s) = (p + s) / w ∧ gcMaxK Lb w (p + s) = (p + s - 2) / w + 1 at hex_ps
  change gcMinK Lb w d_hi = d_hi / w ∧ gcMaxK Lb w d_hi = (d_hi - 2) / w + 1 at hex_dh
  have hkb_eq : gcMaxK Lb w d_hi = gcMaxK Lb w (p + s) := by
    dsimp [d_hi] at hex_dh ⊢; split_ifs at hex_dh ⊢ with h1
    · rw [hex_dh.2, hex_ps.2]
      have hdiv := Nat.div_add_mod (p + s) w
      have hq1 : 1 ≤ (p + s) / w := by
        by_contra h0; have : (p + s) / w = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero, zero_add] at hdiv; omega
      have hmul := h3_mul_pred_add (a := w) (b := (p + s) / w) hq1
      have hA : p + s - 2 = w * ((p + s) / w - 1) + (w - 1) := by omega
      have hB : p + s - 1 - 2 = w * ((p + s) / w - 1) + (w - 2) := by omega
      have h0a : (w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
      have h0b : (w - 2) / w = 0 := Nat.div_eq_of_lt (by omega)
      rw [hA, hB, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), h0a, h0b]
    · rfl
  have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := v) (t := p) hn2 hv3 (by omega)
    (by change p ≤ Lc.sum + (v - 1) - 1; omega)
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v p at hpt_c
  have hc_mono : gcMaxK Lc v p ≤ gcMaxK Lc v d_hi := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega) (by omega)
  have hc_mono2 : gcMaxK Lc v d_hi ≤ gcMaxK Lc v (p + s) := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) hd_le_ps (by omega)
  have hlo_c_eq : gcMinK Lc' v p = gcMinK Lc v p := by
    have h1 := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
    have h2 := gcMinK_spec (L := Lc') (w := v) (t := p) (by omega)
    have hLc_sum_e : n + v * (j - 1) = d - v := by
      have h0 := hLc_s; simp only [Lc, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at h0
      rw [mul_comm (j - 1) v] at h0; omega
    have hle_L : gcMinK Lc v p ≤ Lc'.length := by
      by_contra hgt; push Not at hgt
      have hlt := h1.2.2 (Lc.length - 1) (by omega)
      rw [sh_const1_list_maxSum n (j - 1) v (Lc.length - 1) (by omega)] at hlt
      split_ifs at hlt with hcond
      · clear * - hcond hlen hn2; omega
      · clear * - hlt hlen hLc_sum_e hpqs hq4 hs1 hv3 hn2; omega
    have hA : gcMinK Lc' v p ≤ gcMinK Lc v p := by
      by_contra hgt; push Not at hgt
      have hlt := h2.2.2 (gcMinK Lc v p) hgt
      rw [sh_const1_list_maxSum (n - 1) (j - 1) v (gcMinK Lc v p) (by omega)] at hlt
      have hge := h1.2.1; rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p) (by omega)] at hge
      split_ifs at hlt hge <;> omega
    have hB : gcMinK Lc v p ≤ gcMinK Lc' v p := by
      by_contra hlt; push Not at hlt
      have hlt' := h1.2.2 (gcMinK Lc' v p) hlt
      have hle2 : gcMinK Lc' v p ≤ (n - 1) + (j - 1) := by have := h2.1; omega
      rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc' v p) (by omega)] at hlt'
      have hge := h2.2.1; rw [sh_const1_list_maxSum (n - 1) (j - 1) v (gcMinK Lc' v p) hle2] at hge
      split_ifs at hlt' hge <;> omega
    omega
  have hhi_c'_ge : gcMaxK Lc v (p + s) ≤ gcMaxK Lc' v d_hi + 1 := by
    dsimp [d_hi]; split_ifs with h1
    · have hM1 := gcMaxK_spec (L := Lc) (w := v) (t := p + s) (by omega) (by omega) (by omega)
      have hM2 := gcMaxK_spec (L := Lc') (w := v) (t := p + s - 1) (by omega) (by omega) (by omega)
      by_cases h0 : gcMaxK Lc v (p + s) = 0
      · omega
      · by_contra hgt; push Not at hgt
        have hM1_1 := hM1.1
        have hbig := hM2.2.2 (gcMaxK Lc v (p + s) - 1) (by omega) (by omega)
        rw [sh_const1_list_minSum (n - 1) (j - 1) v (gcMaxK Lc v (p + s) - 1) (by omega)] at hbig
        have hle := hM1.2.1; rw [sh_const1_list_minSum n (j - 1) v (gcMaxK Lc v (p + s)) (by omega)] at hle
        rw [show gcMaxK Lc v (p + s) - 1 - (n - 1) = gcMaxK Lc v (p + s) - n by clear * - hn2; omega] at hbig
        split_ifs at hbig hle <;> omega
    · exact h3_A0_ge2_hiB_ge hq4 hs1 hpqs hv3 hj2 hn2 hsumc
  set T := p - 1 - 2 * h
  have hdh_nn : 0 ≤ (d_hi - 2) / w := Nat.zero_le _
  have h2h1 : 2 * h + 1 ≤ p := by
    have h1 : 1 ≤ gcMaxK Lb w d_hi := by rw [hex_dh.2]; clear * - hdh_nn; omega
    clear * - hhi_le h1 hpt_c hc_mono; omega
  have hlo_le_T : p / w + gcMinK Lc v p ≤ T := by
    have hbp : p / w ≤ (d_hi - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by omega : p ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    by_cases hlt_p : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h ≤ p
    · rw [hex_dh.2] at hlt_p; clear * - hlt_p hbp hpt_c hc_mono h2h1; omega
    · have heq_p1 : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h = p + 1 := by clear * - hhi_le hlt_p; omega
      have hrb := (hhi_not_A heq_p1).1
      have hdh2 : d_hi % w = 2 := by
        rw [hex_dh.2] at hrb
        have hle : d_hi / w ≤ (d_hi - 2) / w + 1 :=
          le_trans (Nat.div_le_div_right (by omega : d_hi ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
        rcases (h3_const1_m1_v1_end hw3 (by omega) hle le_rfl).1 (by omega) |>.2 with h1 | h2
        · exact absurd h1 hd_not1
        · exact h2
      have hdiv_d := Nat.div_add_mod d_hi w
      have hB2 : (d_hi - 2) / w + 1 = d_hi / w + 1 := by
        rw [show d_hi - 2 = w * (d_hi / w) by clear * - hdiv_d hdh2; omega, Nat.mul_div_right _ (by omega)]
      have hpd : p / w ≤ d_hi / w := Nat.div_le_div_right (by clear * - hd_lt; omega)
      rw [hex_dh.2, hB2] at heq_p1; clear * - heq_p1 hpd hpt_c hc_mono h2h1; omega
  have hhi_c'_ge_T : T ≤ gcMaxK Lb w d_hi + gcMaxK Lc' v d_hi := by omega
  by_cases hB2c_ok :
      (gcMaxK Lb w d_hi + gcMaxK Lc' v d_hi = T →
        1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 ∨ 1 + (d_hi - 1 - gcMaxK Lc' v d_hi) % (v - 1) ≥ 2) ∧
      (p / w + gcMinK Lc v p = T →
        1 + (p - 1 - p / w) % (w - 1) ≤ w - 2 ∨ 1 + (p - 1 - gcMinK Lc v p) % (v - 1) ≤ v - 2)
  · exact h3_A0_m1_ge2_nondiv_hi_B2c hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 hn2 hwv7 hsumb hsumc hcard
      h2h1 hd_lt hd_le_ps hd_not1 hd_not0 hlo_c_eq hlo_le_T hhi_c'_ge_T hB2c_ok.1 hB2c_ok.2
  · by_cases hv4 : 4 ≤ v
    · exact h3_A0_m1_ge2_nondiv_hi_B2b hh2 hq4 hqp hs1 hpqs hw3 hk2 hv4 hj2 hn2 hsumb hsumc hcard
        hnondiv hhi_le hhi_not_A hB2c_ok hhi_ps_ge hkb_eq hlo_le_T h2h1 hd_lt hd_le_ps
    · have hv3e : v = 3 := by omega
      subst hv3e
      exact False.elim (h3_A0_m1_ge2_nondiv_hi_v3_absurd hh2 hq4 hqp hs1 hpqs (by omega) hk2 hj2 hn2
        hsumb hsumc hcard hnondiv hhi_le hhi_not_A hB2c_ok hhi_ps_ge hkb_eq hhi_c'_ge h2h1 hd_lt hd_le_ps hd_not1)

/-- Helper: structural deductions for `h3_A0_m1_ge2_nondiv_gap2`. -/
private lemma h3_A0_m1_ge2_nondiv_gap2_facts {d h p q s w k v j n d_hi : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d)
    (hd_lt : p < d_hi) (hd_le_ps : d_hi ≤ p + s) (hd_not1 : d_hi % w ≠ 1)
    (hhi_gt1 : p + 2 ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi + 2 * h)
    (hlo_le4 : gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p +
      gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p ≤ p - 4)
    (hgap2 : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi =
      gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p +
      gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p + 2 ∧
      (p - 1 - (gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
        gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi)) % 2 = 0)
    (hrt_both : (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) = 0 ∧
      (d_hi - 1 - gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) = 0)
    (hlt_both : (p - 1 - gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p) % (w - 1) = w - 2 ∧
      (p - 1 - gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p) % (v - 1) = v - 2) :
    let Lc := List.replicate n 1 ++ List.replicate (j - 1) v
    p % w = 0 ∧ d_hi = p + 2 ∧ n = 2 ∧ 1 ≤ gcMinK Lc v p ∧
      p = v * gcMinK Lc v p ∧ 3 ≤ h ∧ 2 ≤ p / w ∧ 3 ≤ k ∧ v + 2 ≤ q + s := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set lo_p := gcMinK Lb w p + gcMinK Lc v p
  set hi_A := gcMaxK Lb w d_hi + gcMaxK Lc v d_hi
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  change gcMinK Lb w p = p / w ∧ gcMaxK Lb w p = (p - 2) / w + 1 at hex_p
  change gcMinK Lb w d_hi = d_hi / w ∧ gcMaxK Lb w d_hi = (d_hi - 2) / w + 1 at hex_dh
  have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := v) (t := p) hn2 hv3 (by omega)
    (by change p ≤ Lc.sum + (v - 1) - 1; omega)
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v p at hpt_c
  have hc_mono : gcMaxK Lc v p ≤ gcMaxK Lc v d_hi := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega) (by omega)
  have hdiv_p := Nat.div_add_mod p w; have hmod_p := Nat.mod_lt p (by omega : 0 < w)
  have hdiv_d := Nat.div_add_mod d_hi w; have hmod_d := Nat.mod_lt d_hi (by omega : 0 < w)
  have hdh2 : d_hi % w = 2 := by
    change (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) = 0 ∧ _ at hrt_both
    rw [hex_dh.2] at hrt_both
    have hle : d_hi / w ≤ (d_hi - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by omega : d_hi ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    rcases (h3_const1_m1_v1_end hw3 (by omega) hle le_rfl).1 hrt_both.1 |>.2 with h1 | h2
    · exact absurd h1 hd_not1
    · exact h2
  have hB2 : (d_hi - 2) / w + 1 = d_hi / w + 1 := by
    rw [show d_hi - 2 = w * (d_hi / w) by clear * - hdiv_d hdh2; omega, Nat.mul_div_right _ (by omega)]
  have hkb_gap : gcMaxK Lb w d_hi ≤ gcMinK Lb w p + 1 := by
    change hi_A = lo_p + 2 ∧ _ at hgap2; dsimp only [hi_A, lo_p] at hgap2
    clear * - hgap2 hpt_c hc_mono; omega
  rw [hex_p.1, hex_dh.2, hB2] at hkb_gap
  have hd_div_eq : d_hi / w = p / w := by
    have h1 : p / w ≤ d_hi / w := Nat.div_le_div_right (by clear * - hd_lt; omega)
    clear * - h1 hkb_gap; omega
  have hpw0m : p % w = 0 ∨ p % w = w - 1 := by
    change (p - 1 - gcMinK Lb w p) % (w - 1) = w - 2 ∧ _ at hlt_both
    rw [hex_p.1] at hlt_both
    have hle : p / w ≤ (p - 2) / w + 1 :=
      le_trans (Nat.div_le_div_right (by clear * - hw3 hq4 hqp; omega : p ≤ p - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
    exact (h3_const1_m1_v1_end hw3 (by clear * - hq4 hqp; omega) le_rfl hle).2 hlt_both.1 |>.2
  have hpw0 : p % w = 0 := by
    rw [hd_div_eq] at hdiv_d
    rcases hpw0m with h0 | hm; exact h0; clear * - hdiv_p hdiv_d hdh2 hm hd_lt hw3; omega
  have hdh_e : d_hi = p + 2 := by rw [hd_div_eq] at hdiv_d; clear * - hdiv_p hdiv_d hdh2 hpw0; omega
  have hs2 : 2 ≤ s := by clear * - hdh_e hd_le_ps; omega
  have hgc := h3_const1_m2_gap1 (p := p) (q := q + s - 2) (s := 2) (w := v) (k := j) (m := n)
    (by omega) (by omega) (by omega) (by omega) hv3 hj2 hn2 hsumc
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v (p + 2) ∧
    (gcMaxK Lc v (p + 2) = gcMinK Lc v p + 1 →
      n = 2 ∧ 1 ≤ gcMinK Lc v p ∧ gcMinK Lc v p ≤ j ∧
      v * gcMinK Lc v p ≤ p ∧ p + 2 ≤ v * gcMinK Lc v p + 2) at hgc
  have hkc_gap1 : gcMaxK Lc v (p + 2) = gcMinK Lc v p + 1 := by
    have hkb_eq1 : gcMaxK Lb w d_hi = gcMinK Lb w p + 1 := by
      rw [hex_p.1, hex_dh.2, hB2, hd_div_eq]
    change hi_A = lo_p + 2 ∧ _ at hgap2; dsimp only [hi_A, lo_p] at hgap2
    rw [hdh_e] at hgap2 hkb_eq1
    clear * - hgap2 hkb_eq1; omega
  rcases hgc.2 hkc_gap1 with ⟨hn2e, hkc1, _, hvk_le, hps_ub⟩
  have hp_v : p = v * gcMinK Lc v p := by clear * - hvk_le hps_ub; omega
  have hhk3 : 3 ≤ h := by
    change p + 2 ≤ hi_A + 2 * h at hhi_gt1
    change lo_p ≤ p - 4 at hlo_le4
    change hi_A = lo_p + 2 ∧ (p - 1 - hi_A) % 2 = 0 at hgap2
    by_contra hlt; have hh2e : h = 2 := by clear * - hlt hh2; omega
    subst hh2e; clear * - hhi_gt1 hlo_le4 hgap2 hq4 hqp; omega
  have hp1 : 1 ≤ p / w := by
    by_contra h0; have : p / w = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero, hpw0] at hdiv_p; clear * - hdiv_p hq4 hqp; omega
  have hpw2 : 2 ≤ p / w := by
    by_contra hlt; have hpw1 : p / w = 1 := by clear * - hlt hp1; omega
    have hpw_e : p = w := by rw [hpw1, mul_one, hpw0, add_zero] at hdiv_p; exact hdiv_p.symm
    have hmod1 : d % v = 1 := by
      rw [← hsumb, ← hpw_e, hp_v, show v * gcMinK Lc v p * k + 1 = v * (gcMinK Lc v p * k) + 1 by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv3; omega)]
    have hmod2 : d % v = 2 := by
      rw [← hsumc, hn2e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hv3; omega)]
    clear * - hmod1 hmod2; omega
  have hk3 : 3 ≤ k := by
    have h2w : w * 2 ≤ p := by have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hpw2; clear * - this hdiv_p hpw0; omega
    by_contra hlt; have hk2e : k = 2 := by clear * - hlt hk2; omega
    subst hk2e; clear * - h2w hsumb hpqs hq4 hs2; omega
  have hv_le_q1 : v + 2 ≤ q + s := by
    have h1 : v * j = p + q + s - 2 := by clear * - hsumc hpqs hn2e; omega
    have hle : gcMinK Lc v p + 1 ≤ j := by
      by_contra hgt; have : v * j ≤ v * gcMinK Lc v p := Nat.mul_le_mul_left v (by omega); clear * - this h1 hp_v hq4 hs2; omega
    have h2 : v * (j - gcMinK Lc v p) = q + s - 2 := by
      have : v * j = v * (j - gcMinK Lc v p) + v * gcMinK Lc v p := by
        rw [← mul_add, Nat.sub_add_cancel (by clear * - hle; omega)]
      clear * - this h1 hp_v; omega
    have h3 : v * 1 ≤ v * (j - gcMinK Lc v p) := Nat.mul_le_mul_left v (by clear * - hle; omega)
    clear * - h2 h3 hs2 hq4; omega
  exact ⟨hpw0, hdh_e, hn2e, hkc1, hp_v, hhk3, hpw2, hk3, hv_le_q1⟩

/-- Helper: `gap2` (`s ≥ 2, n = 2, w ∣ p, v ∣ p, d_hi = p + 2`) fallback extracted from `h3_A0_m1_ge2_nondiv`. -/
private lemma h3_A0_m1_ge2_nondiv_gap2 {d h p q s w k v j n d_hi : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hd_lt : p < d_hi) (hd_le_ps : d_hi ≤ p + s) (hd_not1 : d_hi % w ≠ 1)
    (hhi_gt1 : p + 2 ≤ gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi + 2 * h)
    (hlo_le4 : gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p +
      gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p ≤ p - 4)
    (hgap2 : gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
      gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi =
      gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p +
      gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p + 2 ∧
      (p - 1 - (gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi +
        gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi)) % 2 = 0)
    (hrt_both : (d_hi - 1 - gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w d_hi) % (w - 1) = 0 ∧
      (d_hi - 1 - gcMaxK (List.replicate n 1 ++ List.replicate (j - 1) v) v d_hi) % (v - 1) = 0)
    (hlt_both : (p - 1 - gcMinK (List.replicate 1 1 ++ List.replicate (k - 1) w) w p) % (w - 1) = w - 2 ∧
      (p - 1 - gcMinK (List.replicate n 1 ++ List.replicate (j - 1) v) v p) % (v - 1) = v - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set lo_p := gcMinK Lb w p + gcMinK Lc v p
  set hi_A := gcMaxK Lb w d_hi + gcMaxK Lc v d_hi
  change p + 2 ≤ hi_A + 2 * h at hhi_gt1
  change lo_p ≤ p - 4 at hlo_le4
  change hi_A = lo_p + 2 ∧ (p - 1 - hi_A) % 2 = 0 at hgap2
  rcases h3_A0_m1_ge2_nondiv_gap2_facts hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 hn2 hsumb hsumc
      hd_lt hd_le_ps hd_not1 hhi_gt1 hlo_le4 hgap2 hrt_both hlt_both with
    ⟨hpw0, hdh_e, hn2e, hkc1, hp_v, hhk3, hpw2, hk3, hv_le_q1⟩
  change 1 ≤ gcMinK Lc v p at hkc1
  change p = v * gcMinK Lc v p at hp_v
  have hs2 : 2 ≤ s := by clear * - hdh_e hd_le_ps; omega
  have hp1 : 1 ≤ p / w := by clear * - hpw2; omega
  have hdiv_p := Nat.div_add_mod p w
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  change gcMinK Lb w p = p / w ∧ gcMaxK Lb w p = (p - 2) / w + 1 at hex_p
  set Lb2 := List.replicate 1 1 ++ List.replicate (k - 2) w
  set Lc2 := List.replicate n 1 ++ List.replicate (j - 2) v
  have hLb2_s : Lb2.sum + 2 * w = d := h3_const1_sum_add_2w (by omega) hsumb
  have hLc2_s : Lc2.sum + 2 * v = d := h3_const1_sum_add_2w hj2 hsumc
  have hsb_lo : (w - 2) + 2 ≤ p - 1 := by
    have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w hpw2
    clear * - this hdiv_p hpw0 hw3; omega
  set d_hi_op := min (p + 1) (Lc2.sum + (v - 1) - 1)
  have hmul_pw := h3_mul_pred_add (a := w) (b := p / w) hp1
  have hmod_lo : (p - 1 - (w - 2)) / w = p / w - 1 ∧ (p - 1 - (w - 2)) % w = 1 := by
    have h1 : p - 1 - (w - 2) = w * (p / w - 1) + 1 := by clear * - hdiv_p hpw0 hmul_pw hw3; omega
    have h0 : 1 / w = 0 := Nat.div_eq_of_lt (by omega)
    exact ⟨by rw [h1, Nat.mul_add_div (by omega), h0, add_zero],
      by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
  have hd_op_ge : p ≤ d_hi_op := le_min (by omega) (by clear * - hLc2_s hpqs hv_le_q1 hv3; omega)
  have hd_op_not1 : (d_hi_op - (w - 2)) % w ≠ 1 := by
    by_cases hdp1 : d_hi_op = p + 1
    · rw [hdp1, show p + 1 - (w - 2) = w * (p / w - 1) + 3 by clear * - hdiv_p hpw0 hmul_pw hw3; omega]
      by_cases hw3e : w = 3
      · subst hw3e
        rw [show 3 * (p / 3 - 1) + 3 = 3 * (p / 3) by clear * - hp1; omega, Nat.mul_mod_right]; omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hw3 hw3e; omega)]; clear * - hw3 hw3e; omega
    · have hdp : d_hi_op = p := by have : d_hi_op ≤ p + 1 := min_le_left _ _; clear * - this hd_op_ge hdp1; omega
      rw [hdp, show p - (w - 2) = w * (p / w - 1) + 2 by clear * - hdiv_p hpw0 hmul_pw hw3; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hw3; omega)]; omega
  have hex_op_lo := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := p - 1 - (w - 2)) hw3 (by omega) (by omega) (by
    have := h3_mul_pred_add (a := w) (b := k) (by omega); clear * - this hsumb hpqs hq4 hs2 hw3; omega)
  have hex_op_hi := h3_const1_m1_exact_le (w := w) (k := k - 1) (t := d_hi_op - (w - 2)) hw3 (by omega) (by omega) (by
    have hmw := h3_mul_pred_add (a := w) (b := k) (by omega); have hdle : d_hi_op ≤ p + 1 := min_le_left _ _; clear * - hmw hdle hsumb hpqs hq4 hs2 hw3; omega)
  simp only [show k - 1 - 1 = k - 2 by clear * - hk3; omega] at hex_op_lo hex_op_hi
  change gcMinK Lb2 w (p - 1 - (w - 2)) = (p - 1 - (w - 2)) / w ∧ _ at hex_op_lo
  change _ ∧ gcMaxK Lb2 w (d_hi_op - (w - 2)) = (d_hi_op - (w - 2) - 2) / w + 1 at hex_op_hi
  have hlo_c_op : gcMinK Lc2 v (p - 1) ≤ gcMinK Lc v p := by
    have hcm2 := gcMinK_spec (L := Lc2) (w := v) (t := p - 1) (by clear * - hLc2_s hpqs hv_le_q1 hv3 hq4 hqp; omega)
    by_contra hgt; push Not at hgt
    have hlt := hcm2.2.2 (gcMinK Lc v p) hgt
    have hle_j2 : gcMinK Lc v p ≤ j - 2 ∨ gcMinK Lc v p = j - 1 := by
      have h1 : v * (gcMinK Lc v p + 1) ≤ v * j := by
        have : v * (gcMinK Lc v p + 1) = v * gcMinK Lc v p + v := by ring
        clear * - this hsumc hpqs hp_v hn2e hv_le_q1; omega
      have h2 : gcMinK Lc v p + 1 ≤ j := Nat.le_of_mul_le_mul_left h1 (by clear * - hv3; omega)
      clear * - h2 hj2; omega
    rcases hle_j2 with hle2 | heq1
    · rw [sh_const1_list_maxSum n (j - 2) v (gcMinK Lc v p) (by clear * - hle2 hn2; omega), if_pos hle2] at hlt
      clear * - hlt hp_v hv3; omega
    · rw [sh_const1_list_maxSum n (j - 2) v (gcMinK Lc v p) (by clear * - heq1 hn2 hj2; omega), if_neg (by clear * - heq1 hj2; omega)] at hlt
      have hmv := h3_mul_pred_add (a := v) (b := j - 1) (by clear * - heq1 hkc1; omega)
      rw [show j - 1 - 1 = j - 2 by clear * - hj2; omega] at hmv
      rw [heq1] at hp_v; clear * - hlt hmv hp_v heq1 hv3 hj2; omega
  have hhi_c_op : gcMinK Lc v p + 1 ≤ gcMaxK Lc2 v d_hi_op := by
    have hM := gcMaxK_spec (L := Lc2) (w := v) (t := d_hi_op) (by clear * - hv3; omega)
      (by clear * - hd_op_ge hq4 hqp; omega) (le_trans (min_le_right _ _) (by clear * - hv3; omega))
    by_contra hlt; push Not at hlt
    have hle_len : gcMinK Lc v p + 1 ≤ Lc2.length := by
      have h1 : v * (gcMinK Lc v p + 1) ≤ v * j := by
        have : v * (gcMinK Lc v p + 1) = v * gcMinK Lc v p + v := by ring
        clear * - this hsumc hpqs hp_v hn2e hv_le_q1; omega
      have h2 : gcMinK Lc v p + 1 ≤ j := Nat.le_of_mul_le_mul_left h1 (by clear * - hv3; omega)
      simp only [Lc2, List.length_append, List.length_replicate]; clear * - h2 hn2e hj2; omega
    have hbig := hM.2.2 (gcMinK Lc v p + 1) hle_len (by clear * - hlt; omega)
    rw [sh_const1_list_minSum n (j - 2) v (gcMinK Lc v p + 1) (by simp only [Lc2, List.length_append, List.length_replicate] at hle_len; exact hle_len)] at hbig
    split_ifs at hbig with hle_n
    · clear * - hbig hle_n hn2e hd_op_ge hq4 hqp; omega
    · have hmv := h3_mul_pred_add (a := v) (b := gcMinK Lc v p) hkc1
      rw [hn2e, show gcMinK Lc v p + 1 - 2 = gcMinK Lc v p - 1 by clear * - hkc1; omega] at hbig
      clear * - hbig hmv hp_v hd_op_ge hv3; omega
  have hhi_b_op : p / w ≤ gcMaxK Lb2 w (d_hi_op - (w - 2)) := by
    rw [hex_op_hi.2]
    have h1 : w * (p / w - 1) ≤ d_hi_op - (w - 2) - 2 := by clear * - hdiv_p hpw0 hmul_pw hd_op_ge hw3; omega
    have h2 := Nat.div_le_div_right (c := w) h1
    rw [Nat.mul_div_right _ (by clear * - hw3; omega)] at h2; clear * - h2 hp1; omega
  set h1 := (p - 1 - hi_A) / 2
  have hT : p - 3 - 2 * h1 = lo_p := by dsimp only [h1]; clear * - hgap2 hlo_le4 hq4 hqp; omega
  rcases h3_gc_const1_const1_ge12 (a1 := 1) (b1 := k - 2) (w := w) (a2 := n) (b2 := j - 2) (v := v)
      (d_lo := p - 1) (d_hi := d_hi_op) (sb := w - 2) (target := lo_p)
      le_rfl hn2 hw3 hv3 hwv7 (by clear * - hd_op_ge hq4 hqp; omega) hsb_lo (by
        have : d_hi_op ≤ p + 1 := min_le_left _ _
        change d_hi_op ≤ Lb2.sum + (w - 1) - 1 + (w - 2); clear * - this hLb2_s hpqs hq4 hs2 hw3; omega)
      (by change d_hi_op ≤ Lc2.sum + (v - 1) - 1; exact min_le_right _ _)
      (fun _ => hd_op_not1) (fun _ _ => by rw [hmod_lo.2]; omega)
      (by change gcMinK Lb2 w (p - 1 - (w - 2)) + gcMinK Lc2 v (p - 1) ≤ lo_p
          rw [hex_op_lo.1, hmod_lo.1]; dsimp only [lo_p]; rw [hex_p.1]; clear * - hlo_c_op hp1; omega)
      (by change lo_p ≤ gcMaxK Lb2 w (d_hi_op - (w - 2)) + gcMaxK Lc2 v d_hi_op
          dsimp only [lo_p]; rw [hex_p.1]; clear * - hhi_b_op hhi_c_op; omega)
      (fun heq => by
        change gcMaxK Lb2 w (d_hi_op - (w - 2)) + gcMaxK Lc2 v d_hi_op = lo_p at heq
        dsimp only [lo_p] at heq; rw [hex_p.1] at heq; clear * - heq hhi_b_op hhi_c_op; omega)
      (fun heq => by
        change gcMinK Lb2 w (p - 1 - (w - 2)) + gcMinK Lc2 v (p - 1) = lo_p at heq
        dsimp only [lo_p] at heq; rw [hex_op_lo.1, hmod_lo.1, hex_p.1] at heq; clear * - heq hlo_c_op hp1; omega) with
    ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
  exact h3_A0_glue_opWB (h1 := h1) (d1 := d1) hh2 hq4 hqp hs1 hpqs hw3 (by clear * - hk3; omega) le_rfl hv3 hj2 (by clear * - hn2; omega) hsumb hsumc hcard
    (by dsimp only [h1]; clear * - hhi_gt1 hgap2 hhk3 hq4 hqp; omega)
    (by dsimp only [h1]; clear * - hgap2 hq4 hqp; omega) hd1l
    (by have := min_le_left (p + 1) (Lc2.sum + (v - 1) - 1); clear * - hd1h this hs2 hq4 hqp; omega)
    hb_eq hc_eq (by clear * - hbc_c hT; omega) hbs1 hcs1 hww hvv hw1l hw2l hv1l hv2l h31 h32
    (Or.inl (by dsimp only [h1]; clear * - hlo_le4 hgap2 hq4 hqp; omega))
    (Or.inl (by dsimp only [h1]; clear * - hhi_gt1 hgap2 hhk3 hq4 hqp; omega))

/-- Helper: `A0_m1_ge2` `nondiv` (`¬ (s = 1 ∧ p % w = 0)`) main theorem. -/
private lemma h3_A0_m1_ge2_nondiv {d h p q s w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q)
    (hnondiv : ¬ (s = 1 ∧ p % w = 0)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  set Lc := List.replicate n 1 ++ List.replicate (j - 1) v
  set d_hi := if (p + s) % w = 1 then p + s - 1 else p + s
  have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
  have hLc_s : Lc.sum + v = d := h3_const1_sum_add_w (by omega) hsumc
  have hlen : Lc.length = n + (j - 1) := by simp [Lc]
  have hd_lt : p < d_hi := by
    dsimp [d_hi]; split_ifs with h1
    · by_cases hs1e : s = 1
      · exfalso; apply hnondiv; refine ⟨hs1e, ?_⟩
        rw [hs1e] at h1; have hmod := Nat.mod_lt p (by omega : 0 < w)
        have h2 : (p + 1) % w = (p % w + 1 % w) % w := Nat.add_mod _ _ _
        rw [Nat.mod_eq_of_lt (by omega : 1 < w)] at h2
        by_cases hpm : p % w = w - 1
        · rw [hpm, show w - 1 + 1 = w by omega, Nat.mod_self] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega : p % w + 1 < w)] at h2; omega
      · omega
    · omega
  have hd_le_ps : d_hi ≤ p + s := by dsimp [d_hi]; split_ifs <;> omega
  have hd_not1 : d_hi % w ≠ 1 := by
    dsimp [d_hi]; split_ifs with h1
    · have hdiv := Nat.div_add_mod (p + s) w
      rw [show p + s - 1 = w * ((p + s) / w) by omega, Nat.mul_mod_right]; omega
    · exact h1
  have hd_not0 : d_hi = p + 1 → p % w ≠ 0 := by
    intro heq hp0; dsimp [d_hi] at heq; split_ifs at heq with h1
    · have hdiv := Nat.div_add_mod p w
      have h2 : (p + s) % w = 2 := by
        rw [show p + s = w * (p / w) + 2 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact hnondiv ⟨by omega, hp0⟩
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  have hex_dh := h3_const1_m1_exact_le (w := w) (k := k) (t := d_hi) hw3 (by omega) (by omega) (by omega)
  set lo_p := gcMinK Lb w p + gcMinK Lc v p
  set hi_A := gcMaxK Lb w d_hi + gcMaxK Lc v d_hi
  have hlo_le3 : lo_p ≤ p - 3 :=
    h3_lo_p_le_sub3 (sh_const1_list_pairwise 1 (k - 1) w (by omega))
      (sh_const1_list_pairwise n (j - 1) v (by omega))
      (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
      (fun y hy => by rcases sh_const1_list_mem hy with rfl | rfl <;> omega)
      hw3 hv3 hh2 hq4 hqp hs1 hpqs hLb_s hLc_s (by simp only [Lb, Lc, List.length_append, List.length_replicate]; omega)
  have hpt_c := h3_const1_ge2_pt_gap (a := n) (b := j - 1) (w := v) (t := p) hn2 hv3 (by omega)
    (by change p ≤ Lc.sum + (v - 1) - 1; omega)
  change gcMinK Lc v p + 1 ≤ gcMaxK Lc v p at hpt_c
  have hc_mono : gcMaxK Lc v p ≤ gcMaxK Lc v d_hi := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega) (by omega)
  have hb_mono : gcMinK Lb w p ≤ gcMaxK Lb w d_hi := by
    rw [hex_p.1, hex_dh.2]
    exact le_trans (Nat.div_le_div_right (by omega : p ≤ d_hi - 2 + w)) (by rw [Nat.add_div_right _ (by omega)])
  have hgap1 : lo_p + 1 ≤ hi_A := by omega
  have hrun_A : ∀ h1, 1 ≤ h1 → h1 ≤ h - 1 → 2 * h1 + 1 ≤ p →
      lo_p ≤ p - 1 - 2 * h1 → p - 1 - 2 * h1 ≤ hi_A →
      (hi_A = p - 1 - 2 * h1 →
        1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 ∨
        1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) ≥ 2) →
      (lo_p = p - 1 - 2 * h1 →
        1 + (p - 1 - gcMinK Lb w p) % (w - 1) ≤ w - 2 ∨
        1 + (p - 1 - gcMinK Lc v p) % (v - 1) ≤ v - 2) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
        fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro h1 hh1 hh1_hi h2h1 hloT hhiT hrT hlT
    rcases h3_gc_const1_const1_ge12 (a1 := 1) (b1 := k - 1) (w := w) (a2 := n) (b2 := j - 1) (v := v)
        (d_lo := p) (d_hi := d_hi) (sb := 0) (target := p - 1 - 2 * h1)
        le_rfl hn2 hw3 hv3 hwv7 hd_lt (by omega)
        (by change d_hi ≤ Lb.sum + (w - 1) - 1 + 0; omega)
        (by change d_hi ≤ Lc.sum + (v - 1) - 1; omega)
        (fun _ => by simp only [Nat.sub_zero]; exact hd_not1)
        (fun _ h => by simp only [Nat.sub_zero]; exact hd_not0 h)
        (by simp only [Nat.sub_zero]; exact hloT)
        (by simp only [Nat.sub_zero]; exact hhiT)
        (by simp only [Nat.sub_zero]; exact hrT)
        (by simp only [Nat.sub_zero]; exact hlT) with
      ⟨d1, b1, b2, c1, c2, w1, w2, v1, v2, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv, hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    exact h3_A0_glue_modeA hq4 hqp hs1 hpqs hw3 hk2 le_rfl hv3 hj2 (by omega) hsumb hsumc hcard
      hh1 hh1_hi h2h1 hd1l (le_trans hd1h hd_le_ps) hb_eq hc_eq hbc_c (by omega) hcs1 hww hvv
      hw1l hw2l hv1l hv2l h31 h32
  by_cases hhi_le1 : hi_A + 2 * h ≤ p + 1
  · by_cases hA_hi1 : hi_A + 2 * h = p + 1 ∧
        (1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 ∨ 1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) ≥ 2)
    · exact hrun_A (h - 1) (by omega) le_rfl (by omega) (by omega) (by omega) (fun _ => hA_hi1.2) (fun heq => by omega)
    · exact h3_A0_m1_ge2_nondiv_hi hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 hn2 hwv7 hsumb hsumc hcard hnondiv hhi_le1
        (fun heq => by
          dsimp only at heq ⊢
          change gcMaxK Lb w d_hi + gcMaxK Lc v d_hi + 2 * h = p + 1 at heq
          change 1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) < 2 ∧ 1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) < 2
          by_contra hno; apply hA_hi1; refine ⟨heq, ?_⟩
          by_contra hlt; push Not at hlt; exact hno ⟨by omega, by omega⟩)
  · have hlo_le4 : lo_p ≤ p - 4 := by
      by_contra hgt; have hlo3 : lo_p = p - 3 := by omega
      dsimp only [lo_p] at hlo3
      have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
      have hdw := Nat.mul_div_le p w
      have hkc_le_j : gcMinK Lc v p ≤ j := by
        by_contra hge; push Not at hge
        have hprev := hcm.2.2 (gcMinK Lc v p - 1) (by omega)
        have hcm1 := hcm.1
        rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p - 1) (by omega), if_neg (by omega)] at hprev
        have hvj := h3_mul_pred_add (a := v) (b := j) (by omega)
        have hbl : p / w ≤ k := by
          by_contra hgt; have : w * k ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega); omega
        rw [hex_p.1] at hlo3; omega
      have hvk_p : v * gcMinK Lc v p ≤ p := by
        by_cases h0 : gcMinK Lc v p = 0
        · rw [h0]; simp
        · have hprev := hcm.2.2 (gcMinK Lc v p - 1) (by omega)
          have hcm1 := hcm.1
          rw [sh_const1_list_maxSum n (j - 1) v (gcMinK Lc v p - 1) (by omega), if_pos (by omega)] at hprev
          have hmul := h3_mul_pred_add (a := v) (b := gcMinK Lc v p) (by omega)
          omega
      rw [hex_p.1] at hlo3
      have hp7 : p ≤ 7 := by
        by_cases hw4 : 4 ≤ w
        · have : 4 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw4
          have : 3 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv3
          omega
        · have hv4 : 4 ≤ v := by omega
          have : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3
          have : 4 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv4
          omega
      have hp6 : 6 ≤ p := by omega
      by_cases hp6e : p = 6
      · by_cases hw4 : 4 ≤ w
        · have : 4 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw4
          have : 3 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv3
          have hp12 : p / w = 1 ∧ gcMinK Lc v p = 2 := by omega
          have hv3e : v = 3 := by
            by_contra hne; have : 4 * 2 ≤ v * 2 := Nat.mul_le_mul_right 2 (by omega)
            rw [hp12.2] at hvk_p; omega
          subst hv3e
          have : j ≥ 3 := by omega
          omega
        · have hv4 : 4 ≤ v := by omega
          have : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3
          have : 4 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv4
          have hp21 : p / w = 2 ∧ gcMinK Lc v p = 1 := by omega
          have hw3e : w = 3 := by
            by_contra hne; have : 4 * 2 ≤ w * 2 := Nat.mul_le_mul_right 2 (by omega)
            rw [hp21.1] at hdw; omega
          subst hw3e
          have hs2 : 2 ≤ s := by by_contra hlt; exact hnondiv ⟨by omega, by rw [hp6e]⟩
          omega
      · have hp7e : p = 7 := by omega
        by_cases hw4 : 4 ≤ w
        · have : 4 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw4
          have : 3 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv3
          omega
        · have hv4 : 4 ≤ v := by omega
          have : 3 * (p / w) ≤ w * (p / w) := Nat.mul_le_mul_right _ hw3
          have : 4 * gcMinK Lc v p ≤ v * gcMinK Lc v p := Nat.mul_le_mul_right _ hv4
          omega
    rcases h3_interior_or_small_gap (hi := hi_A) hh2 (by omega) hlo_le4 (by omega) (by omega) with
      ⟨h1, hh1, hh1_hi, h2h1, hlo_lt, hhi_gt⟩ | hgap
    · exact hrun_A h1 hh1 hh1_hi h2h1 (by omega) (by omega) (by omega) (by omega)
    · by_cases htry_hi : (p - 1 - hi_A) % 2 = 0 ∧
          (1 + (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) ≥ 2 ∨ 1 + (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) ≥ 2)
      · set h1 := (p - 1 - hi_A) / 2
        have hT : p - 1 - 2 * h1 = hi_A := by omega
        exact hrun_A h1 (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun _ => htry_hi.2) (fun heq => by omega)
      · by_cases htry_lo : (p - 1 - lo_p) % 2 = 0 ∧ p + 1 ≤ lo_p + 2 * h ∧
            (1 + (p - 1 - gcMinK Lb w p) % (w - 1) ≤ w - 2 ∨ 1 + (p - 1 - gcMinK Lc v p) % (v - 1) ≤ v - 2)
        · set h1 := (p - 1 - lo_p) / 2
          have hT : p - 1 - 2 * h1 = lo_p := by omega
          exact hrun_A h1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun heq => by omega) (fun _ => htry_lo.2.2)
        · have hgap2 : hi_A = lo_p + 2 ∧ (p - 1 - hi_A) % 2 = 0 := by
            rcases hgap with h | h1 | h2
            · omega
            · exfalso
              have hkb_eq : gcMaxK Lb w d_hi = gcMinK Lb w p := by omega
              rw [hex_p.1, hex_dh.2] at hkb_eq
              have hdiv_p := Nat.div_add_mod p w; have hmod_p := Nat.mod_lt p (by omega : 0 < w)
              by_cases hs2 : p + 2 ≤ d_hi
              · have : p / w + 1 ≤ (d_hi - 2) / w + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
                omega
              · have hde : d_hi = p + 1 := by omega
                have hp_ne0 := hd_not0 hde
                have h0p : (p % w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
                have h1' : (p + 1 - 2) / w + 1 = p / w + 1 := by
                  rw [show p + 1 - 2 = w * (p / w) + (p % w - 1) by omega, Nat.mul_add_div (by omega), h0p, add_zero]
                rw [hde, h1'] at hkb_eq; omega
            · exact h2
          have hrt_both : (d_hi - 1 - gcMaxK Lb w d_hi) % (w - 1) = 0 ∧ (d_hi - 1 - gcMaxK Lc v d_hi) % (v - 1) = 0 := by
            by_contra hno; apply htry_hi; refine ⟨hgap2.2, ?_⟩
            by_contra hlt; push Not at hlt; exact hno ⟨by omega, by omega⟩
          have hlt_both : (p - 1 - gcMinK Lb w p) % (w - 1) = w - 2 ∧ (p - 1 - gcMinK Lc v p) % (v - 1) = v - 2 := by
            by_contra hno; apply htry_lo; refine ⟨by clear * - hgap2 hlo_le4 hq4 hqp; omega, by clear * - hhi_le1 hgap2 hlo_le4 hq4 hqp hh2; omega, ?_⟩
            by_contra hlt; push Not at hlt
            have hmw := Nat.mod_lt (p - 1 - gcMinK Lb w p) (by clear * - hw3; omega : 0 < w - 1)
            have hmv := Nat.mod_lt (p - 1 - gcMinK Lc v p) (by clear * - hv3; omega : 0 < v - 1)
            exact hno ⟨by clear * - hlt hmw hw3; omega, by clear * - hlt hmv hv3; omega⟩
          exact h3_A0_m1_ge2_nondiv_gap2 hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 hn2 hwv7 hsumb hsumc hcard
            hd_lt hd_le_ps hd_not1 (by change p + 2 ≤ hi_A + 2 * h; clear * - hhi_le1; omega) hlo_le4 hgap2 hrt_both hlt_both

/-- Subcase A0 (`m = 1`, `2 ≤ n`, `7 ≤ w + v`): complete closure. -/
private lemma h3_const1_A0_m1_ge2 {d h p q s w k v j n : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hj2 : 2 ≤ j) (hn2 : 2 ≤ n) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hsumc : v * j + n = d) (hcard : (k + 1) + (j + n) + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate j v + Multiset.replicate n 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hdiv : s = 1 ∧ p % w = 0
  · rcases hdiv with ⟨rfl, hpw0⟩
    by_cases hk2e : k = 2
    · subst hk2e
      have hpqw : p = w ∧ q = w := by
        have hdiv_w := Nat.div_add_mod p w
        have hp1 : 1 ≤ p / w := by
          by_contra h0; have : p / w = 0 := Nat.eq_zero_of_not_pos h0
          rw [this, mul_zero, hpw0] at hdiv_w; omega
        have hpw1 : p / w = 1 := by
          by_contra hne; have : w * 2 ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega); omega
        rw [hpw1, mul_one, hpw0, add_zero] at hdiv_w; omega
      rcases hpqw with ⟨rfl, rfl⟩
      exact h3_A0_m1_ge2_k2_pqw hh2 (by omega) hpqs hv3 hj2 hn2 hwv7 hsumb hsumc hcard
    · have hk3 : 3 ≤ k := by omega
      by_cases hqv : q ≤ v
      · exact h3_A0_m1_ge2_dir_p hh2 hq4 hqp hpqs hw3 hk3 hv3 hj2 hn2 hwv7 hsumb hsumc hcard hpw0 hqv
      · exact h3_A0_m1_ge2_div_vltq hh2 hq4 hqp hpqs hw3 hk3 hv3 hj2 hn2 hwv7 hsumb hsumc hcard hpw0 (by omega)
  · exact h3_A0_m1_ge2_nondiv hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 hn2 hwv7 hsumb hsumc hcard hdiv

private lemma h3_solve_leaf : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro d h hh2 _hd11 _h72h a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 hrc2 _hr3b _hr3c hcc hmn
  rcases h2_decomp_a ha ha3 hra2 h2a h3a with ⟨p, q, s, hq4, hqp, hs1, hpqs, ha_eq⟩
  have ha_card : a.card = s + 2 := by rw [ha_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate]
  rcases hcc with ⟨w0, v0, hw0, hv0, hwv7, hbw0, hcv0⟩
  rcases sh_decomp_const1 hb hb3 hrb2 ⟨w0, hw0, hbw0⟩ with ⟨w, k, m, hw3, hk2, hm1, hsumb, hcardb, hb_eq⟩
  rcases sh_decomp_const1 hc hc3 hrc2 ⟨v0, hv0, hcv0⟩ with ⟨v, j, n, hv3, hj2, hn1, hsumc, hcardc, hc_eq⟩
  have hw_eq : w = w0 := by
    have hmem : w ∈ b := by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rcases hbw0 w hmem with h1 | h1
    · exact h1
    · omega
  have hv_eq : v = v0 := by
    have hmem : v ∈ c := by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rcases hcv0 v hmem with h1 | h1
    · exact h1
    · omega
  have hbc1 : b.count 1 = m := by
    rw [hb_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    simp [show w ≠ 1 by omega]
  have hcc1 : c.count 1 = n := by
    rw [hc_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    simp [show v ≠ 1 by omega]
  have hm1e : m = 1 := by omega
  subst hm1e
  rw [ha_eq, hb_eq, hc_eq]
  exact h3_const1_A0_m1_ge2 hh2 hq4 hqp hs1 hpqs hw3 hk2 hv3 hj2 (by omega) (by omega) hsumb hsumc (by omega)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H2_R1_H3.h3_solve_leaf
