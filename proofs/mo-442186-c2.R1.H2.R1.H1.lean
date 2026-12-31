import OMAReductions.R_mo_442186_c2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1_H2_R1

namespace OMA.P_mo_442186_c2_R1_H2_R1_H1

def nextSide {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin (2 * E)) where
  toFun k := ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (2 * E - 1)) % (2 * E), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + 1 + (2 * E - 1) = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + (2 * E - 1) + 1 = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

def antipode {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin (2 * E)) where
  toFun k := ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + E + E = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + E + E = k.1 + 2 * E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

def cornerPerm {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :
    Equiv.Perm (Fin (2 * E)) :=
  p.trans (nextSide hE)

noncomputable def cycleWord {α : Type*} (σ : Equiv.Perm α) (k : α) : FreeGroup α :=
  (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
    FreeGroup.of (σ^[i.1] k)).prod

def sidePairingRels {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :
    Set (FreeGroup (Fin (2 * E))) :=
  { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (p k)) ∨
        (∃ k : Fin (2 * E), w = cycleWord (cornerPerm hE p) k) }

abbrev SidePairingGroup {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) :=
  PresentedGroup (sidePairingRels hE p)

def HasOneAntipodalFixed {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))) : Prop :=
  ((∃! e : Fin E, p ⟨e.1, by omega⟩ = antipode hE ⟨e.1, by omega⟩) ∧
    (∀ k : Fin (2 * E), ∀ n : ℕ, (cornerPerm hE p)^[n] k ≠ antipode hE k)) ∨
  ((∀ k : Fin (2 * E), p k ≠ antipode hE k) ∧
    (∃ k₀ : Fin (2 * E),
      (∃ n : ℕ, (cornerPerm hE p)^[n] k₀ = antipode hE k₀) ∧
      ∀ k : Fin (2 * E), (∃ n : ℕ, (cornerPerm hE p)^[n] k = antipode hE k) →
        ∃ m : ℕ, (cornerPerm hE p)^[m] k₀ = k))

/-! ### Part 1: Orbit counting, permutation sign, and antipodal parity -/

section CycleCount

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
noncomputable def orbitFinset (τ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => ∃ n : ℕ, τ^[n] x = y

lemma mem_orbitFinset {τ : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset τ x ↔ ∃ n : ℕ, τ^[n] x = y := by
  classical
  simp [orbitFinset]

lemma self_mem_orbitFinset (τ : Equiv.Perm α) (x : α) : x ∈ orbitFinset τ x :=
  mem_orbitFinset.mpr ⟨0, rfl⟩

lemma mem_periodicPts_perm (τ : Equiv.Perm α) (x : α) : x ∈ Function.periodicPts τ :=
  ⟨orderOf τ, orderOf_pos τ, by
    change (τ ^ orderOf τ) x = x
    rw [pow_orderOf_eq_one]; rfl⟩

lemma orbitFinset_symm {τ : Equiv.Perm α} {x y : α} (h : y ∈ orbitFinset τ x) :
    x ∈ orbitFinset τ y := by
  rw [mem_orbitFinset] at h ⊢
  obtain ⟨n, rfl⟩ := h
  have hper : Function.IsPeriodicPt τ (Function.minimalPeriod τ x) x :=
    Function.isPeriodicPt_minimalPeriod (⇑τ) x
  have hpos : 0 < Function.minimalPeriod τ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm τ x)
  set m := Function.minimalPeriod τ x
  use m - n % m
  rw [← Function.iterate_add_apply]
  have h1 : m - n % m + n = (n / m + 1) * m := by
    have hdm := Nat.div_add_mod n m
    have hlt : n % m < m := Nat.mod_lt n hpos
    have hmul : (n / m + 1) * m = m * (n / m) + m := by ring
    omega
  rw [h1, mul_comm, Function.iterate_mul]
  exact Function.IsFixedPt.iterate hper (n / m + 1)

lemma orbitFinset_eq_of_mem {τ : Equiv.Perm α} {x y : α} (h : y ∈ orbitFinset τ x) :
    orbitFinset τ x = orbitFinset τ y := by
  ext z
  simp only [mem_orbitFinset]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨k, hk⟩ := mem_orbitFinset.mp (orbitFinset_symm h)
    exact ⟨m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨k, rfl⟩ := mem_orbitFinset.mp h
    exact ⟨m + k, by rw [Function.iterate_add_apply]⟩

lemma orbitFinset_eq_iff {τ : Equiv.Perm α} {x y : α} :
    orbitFinset τ x = orbitFinset τ y ↔ ∃ n : ℕ, τ^[n] x = y := by
  constructor
  · intro h
    have hy : y ∈ orbitFinset τ x := by rw [h]; exact self_mem_orbitFinset τ y
    exact mem_orbitFinset.mp hy
  · intro h
    exact orbitFinset_eq_of_mem (mem_orbitFinset.mpr h)

lemma orbitFinset_apply (τ : Equiv.Perm α) (x : α) :
    orbitFinset τ (τ x) = orbitFinset τ x :=
  (orbitFinset_eq_of_mem (mem_orbitFinset.mpr ⟨1, rfl⟩)).symm

noncomputable def numCycles (τ : Equiv.Perm α) : ℕ :=
  (Finset.univ.image (orbitFinset τ)).card

lemma orbitFinset_eq_singleton_iff {τ : Equiv.Perm α} {x : α} :
    orbitFinset τ x = {x} ↔ τ x = x := by
  constructor
  · intro h
    have hmem : τ x ∈ orbitFinset τ x := mem_orbitFinset.mpr ⟨1, rfl⟩
    rw [h, Finset.mem_singleton] at hmem
    exact hmem
  · intro h
    ext y
    simp only [mem_orbitFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact Function.IsFixedPt.iterate h n
    · rintro rfl; exact ⟨0, rfl⟩

lemma mem_orbitFinset_iff_sameCycle {τ : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset τ x ↔ τ.SameCycle x y := by
  rw [mem_orbitFinset]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp [Equiv.Perm.coe_pow]⟩
  · rintro ⟨n, rfl⟩
    have hpos : 0 < orderOf τ := orderOf_pos τ
    set m : ℕ := orderOf τ
    let k : ℕ := (n % (m : ℤ)).toNat
    have hk_eq : (k : ℤ) = n % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
    have hm : τ ^ (m : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    refine ⟨k, ?_⟩
    have hdiv : n = (n % (m : ℤ)) + (m : ℤ) * (n / (m : ℤ)) := by
      have := Int.emod_add_mul_ediv n (m : ℤ); omega
    rw [hdiv, zpow_add, Equiv.Perm.mul_apply, zpow_mul, hm, one_zpow, Equiv.Perm.one_apply,
      ← hk_eq, zpow_natCast, Equiv.Perm.coe_pow]

lemma orbitFinset_eq_cycle_support {τ c : Equiv.Perm α} (hc : c ∈ τ.cycleFactorsFinset)
    {x : α} (hx : x ∈ c.support) : orbitFinset τ x = c.support := by
  have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hiter : ∀ n : ℕ, τ^[n] x = c^[n] x ∧ c^[n] x ∈ c.support := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hx⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      refine ⟨(hsame _ ih.2).symm, ?_⟩
      exact Equiv.Perm.mem_support.mpr fun h0 =>
        (Equiv.Perm.mem_support.mp ih.2) (c.injective h0)
  ext y
  rw [mem_orbitFinset]
  constructor
  · rintro ⟨n, rfl⟩
    rw [(hiter n).1]; exact (hiter n).2
  · intro hy
    have hsc : c.SameCycle x y := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    obtain ⟨k, hk⟩ := mem_orbitFinset.mp (mem_orbitFinset_iff_sameCycle.mpr hsc)
    exact ⟨k, by rw [(hiter k).1, hk]⟩

lemma numCycles_eq_fixed_add_cycleFactors (τ : Equiv.Perm α) :
    numCycles τ = (Finset.univ.filter fun x => τ x = x).card + τ.cycleFactorsFinset.card := by
  classical
  have hdisj : Disjoint
      ((Finset.univ.filter fun x => τ x = x).image (fun x => ({x} : Finset α)))
      (τ.cycleFactorsFinset.image Equiv.Perm.support) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨c, hc, hcS⟩
    have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hcard : 2 ≤ c.support.card := hc_cyc.two_le_card_support
    rw [hcS] at hcard
    simp at hcard
  have hunion : Finset.univ.image (orbitFinset τ) =
      ((Finset.univ.filter fun x => τ x = x).image (fun x => ({x} : Finset α))) ∪
      (τ.cycleFactorsFinset.image Equiv.Perm.support) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : τ x = x
      · left; exact ⟨x, hx, (orbitFinset_eq_singleton_iff.mpr hx).symm⟩
      · right
        have hxsup : x ∈ τ.support := Equiv.Perm.mem_support.mpr hx
        obtain ⟨c, hc, hxc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hxsup
        exact ⟨c, hc, (orbitFinset_eq_cycle_support hc hxc).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨x, orbitFinset_eq_singleton_iff.mpr hx⟩
      · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        exact ⟨x, orbitFinset_eq_cycle_support hc hx⟩
  rw [numCycles, hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)
  · apply Finset.card_image_of_injOn
    intro c1 hc1 c2 hc2 hsup
    by_contra hne
    have hdis := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
    obtain ⟨x, hx1⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1).1.nonempty_support
    exact Finset.disjoint_left.mp hdis hx1 (hsup ▸ hx1)

lemma sign_eq_neg_one_pow_sub_numCycles (τ : Equiv.Perm α) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (Fintype.card α - numCycles τ) := by
  classical
  have hprod : τ.cycleFactorsFinset.noncommProd id
      (fun a ha b hb hab => (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ ha hb hab).commute) = τ :=
    Equiv.Perm.cycleFactorsFinset_noncommProd τ _
  have hsign : Equiv.Perm.sign τ = ∏ c ∈ τ.cycleFactorsFinset, Equiv.Perm.sign c := by
    have hgen : ∀ (s : Finset (Equiv.Perm α))
        (hcomm : Set.Pairwise (s : Set (Equiv.Perm α)) (fun a b => Commute (id a) (id b))),
        Equiv.Perm.sign (s.noncommProd id hcomm) = ∏ c ∈ s, Equiv.Perm.sign c := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; rw [Finset.noncommProd_empty, map_one, Finset.prod_empty]
      | insert a s ha ih =>
        intro hcomm
        have hcomm' : Set.Pairwise (s : Set (Equiv.Perm α)) (fun x y => Commute (id x) (id y)) :=
          hcomm.mono (Finset.subset_insert a s)
        rw [Finset.noncommProd_insert_of_notMem s a id hcomm ha, map_mul, ih hcomm',
          Finset.prod_insert ha, id_eq]
    conv_lhs => rw [← hprod]
    exact hgen _ _
  have hsign2 : ∏ c ∈ τ.cycleFactorsFinset, Equiv.Perm.sign c =
      ∏ c ∈ τ.cycleFactorsFinset, (-1 : ℤˣ) ^ (c.support.card - 1) := by
    apply Finset.prod_congr rfl
    intro c hc
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    rw [hcyc.sign]
    have hpos : 1 ≤ c.support.card := by have := hcyc.two_le_card_support; omega
    have : c.support.card = (c.support.card - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    simp
  rw [hsign, hsign2, Finset.prod_pow_eq_pow_sum]
  have hsum_sup : ∑ c ∈ τ.cycleFactorsFinset, c.support.card = τ.support.card := by
    have hbi : τ.support = τ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext x
      rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [hbi, Finset.card_biUnion]
    intro c1 hc1 c2 hc2 hne
    exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
  have hsum_sub : ∑ c ∈ τ.cycleFactorsFinset, (c.support.card - 1) =
      τ.support.card - τ.cycleFactorsFinset.card := by
    have hle : ∀ c ∈ τ.cycleFactorsFinset, 1 ≤ c.support.card := fun c hc => by
      have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support; omega
    have hadd : (∑ c ∈ τ.cycleFactorsFinset, (c.support.card - 1)) + τ.cycleFactorsFinset.card =
        ∑ c ∈ τ.cycleFactorsFinset, c.support.card := by
      have hcard1 : τ.cycleFactorsFinset.card = ∑ _c ∈ τ.cycleFactorsFinset, 1 := by simp
      rw [hcard1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c hc; have := hle c hc; omega
    omega
  have hfix : (Finset.univ.filter fun x => τ x = x).card + τ.support.card = Fintype.card α := by
    have hcompl : (Finset.univ.filter fun x => τ x = x) = τ.supportᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hcompl, Finset.card_compl]
    have := Finset.card_le_univ τ.support
    omega
  rw [hsum_sub, numCycles_eq_fixed_add_cycleFactors]
  congr 1
  omega

end CycleCount

/-! ### Part 1B: 6-line antipodal parity theorem on `Fin E` -/

section AntipodalParity

def projE {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) : Fin E :=
  ⟨k.1 % E, Nat.mod_lt _ (by omega)⟩

def liftE {E : ℕ} (e : Fin E) : Fin (2 * E) :=
  ⟨e.1, by omega⟩

lemma projE_liftE {E : ℕ} (hE : 1 ≤ E) (e : Fin E) : projE hE (liftE e) = e := by
  ext; simp [projE, liftE, Nat.mod_eq_of_lt e.2]

lemma projE_antipode {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) :
    projE hE (antipode hE k) = projE hE k := by
  ext; dsimp [projE, antipode]
  have hk := k.2
  by_cases h : k.1 < E
  · have h1 : (k.1 + E) % (2 * E) = k.1 + E := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right]
  · have h1 : (k.1 + E) % (2 * E) = k.1 - E := by
      have : k.1 + E = (k.1 - E) + 2 * E := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : k.1 = (k.1 - E) + E := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mod_right]

lemma projE_eq_iff {E : ℕ} (hE : 1 ≤ E) {x y : Fin (2 * E)} :
    projE hE x = projE hE y ↔ x = y ∨ x = antipode hE y := by
  constructor
  · intro h
    have hval : x.1 % E = y.1 % E := congrArg Fin.val h
    have hx := x.2; have hy := y.2
    by_cases h1 : x.1 < E <;> by_cases h2 : y.1 < E
    · left; ext; rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    · right; ext; dsimp [antipode]
      have hy2 : y.1 % E = y.1 - E := by
        have : y.1 = (y.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, hy2] at hval
      have : (y.1 + E) % (2 * E) = y.1 - E := by
        have : y.1 + E = (y.1 - E) + 2 * E := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · right; ext; dsimp [antipode]
      have hx2 : x.1 % E = x.1 - E := by
        have : x.1 = (x.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hx2, Nat.mod_eq_of_lt h2] at hval
      have : (y.1 + E) % (2 * E) = y.1 + E := Nat.mod_eq_of_lt (by omega)
      omega
    · left; ext
      have hx2 : x.1 % E = x.1 - E := by
        have : x.1 = (x.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hy2 : y.1 % E = y.1 - E := by
        have : y.1 = (y.1 - E) + E := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact projE_antipode hE y

lemma antipode_ne_self {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) : antipode hE k ≠ k := by
  intro h
  have hv : (k.1 + E) % (2 * E) = k.1 := congrArg Fin.val h
  have hk := k.2
  by_cases hlt : k.1 < E
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have : (k.1 + E) % (2 * E) = k.1 - E := by
      have : k.1 + E = (k.1 - E) + 2 * E := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

def nextBar {E : ℕ} (hE : 1 ≤ E) : Equiv.Perm (Fin E) where
  toFun k := ⟨(k.1 + 1) % E, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (E - 1)) % E, Nat.mod_lt _ (by omega)⟩
  left_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + 1 + (E - 1) = k.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp
    have hk := k.2
    rw [Nat.mod_add_mod]
    have : k.1 + (E - 1) + 1 = k.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma projE_nextSide {E : ℕ} (hE : 1 ≤ E) (k : Fin (2 * E)) :
    projE hE (nextSide hE k) = nextBar hE (projE hE k) := by
  ext; dsimp [projE, nextSide, nextBar]
  have hdvd : E ∣ 2 * E := ⟨2, by ring⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.add_mod (k.1 % E)]
  simp [Nat.mod_mod]

lemma nextBar_numCycles {E : ℕ} (hE : 1 ≤ E) : numCycles (nextBar hE) = 1 := by
  have hiter : ∀ (n : ℕ) (k : Fin E), ((nextBar hE)^[n] k).1 = (k.1 + n) % E := by
    intro n
    induction n with
    | zero => intro k; simp [Nat.mod_eq_of_lt k.2]
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply']
      change (((nextBar hE)^[n] k).1 + 1) % E = (k.1 + (n + 1)) % E
      rw [ih k, Nat.mod_add_mod, add_assoc]
  have htrans : ∀ x y : Fin E, orbitFinset (nextBar hE) x = orbitFinset (nextBar hE) y := by
    intro x y
    rw [orbitFinset_eq_iff]
    refine ⟨(y.1 + E - x.1) % E, ?_⟩
    ext
    rw [hiter]
    have hx := x.2; have hy := y.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : x.1 + (y.1 + E - x.1) = y.1 + E := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have himg : Finset.univ.image (orbitFinset (nextBar hE)) =
      {orbitFinset (nextBar hE) ⟨0, by omega⟩} := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact htrans x ⟨0, by omega⟩
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [numCycles, himg, Finset.card_singleton]

def pBar {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) : Equiv.Perm (Fin E) where
  toFun e := projE hE (p (liftE e))
  invFun e := projE hE (p (liftE e))
  left_inv e := by
    dsimp only
    have h1 : liftE (projE hE (p (liftE e))) = p (liftE e) ∨
        liftE (projE hE (p (liftE e))) = antipode hE (p (liftE e)) :=
      (projE_eq_iff hE).mp (projE_liftE hE _)
    rcases h1 with h1 | h1
    · rw [h1, hp_inv, projE_liftE]
    · rw [h1, hp_anti, hp_inv, projE_antipode, projE_liftE]
  right_inv e := by
    dsimp only
    have h1 : liftE (projE hE (p (liftE e))) = p (liftE e) ∨
        liftE (projE hE (p (liftE e))) = antipode hE (p (liftE e)) :=
      (projE_eq_iff hE).mp (projE_liftE hE _)
    rcases h1 with h1 | h1
    · rw [h1, hp_inv, projE_liftE]
    · rw [h1, hp_anti, hp_inv, projE_antipode, projE_liftE]

lemma projE_p {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    projE hE (p k) = pBar hE p hp_inv hp_anti (projE hE k) := by
  dsimp [pBar]
  have h1 : liftE (projE hE k) = k ∨ liftE (projE hE k) = antipode hE k :=
    (projE_eq_iff hE).mp (projE_liftE hE _)
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1, hp_anti, projE_antipode]

lemma pBar_involution {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (e : Fin E) :
    pBar hE p hp_inv hp_anti (pBar hE p hp_inv hp_anti e) = e :=
  (pBar hE p hp_inv hp_anti).left_inv e

lemma pBar_fix_iff {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k) (hp_fix : ∀ k, p k ≠ k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (e : Fin E) :
    pBar hE p hp_inv hp_anti e = e ↔ p (liftE e) = antipode hE (liftE e) := by
  change projE hE (p (liftE e)) = e ↔ _
  conv_lhs => rhs; rw [← projE_liftE hE e]
  rw [projE_eq_iff hE]
  have hne := hp_fix (liftE e)
  tauto

lemma involution_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (hinv : ∀ x, τ (τ x) = x) :
    2 * numCycles τ = Fintype.card α + (Finset.univ.filter fun x => τ x = x).card := by
  classical
  have hsup : 2 * τ.cycleFactorsFinset.card = τ.support.card := by
    have hbi : τ.support = τ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext x
      rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [hbi, Finset.card_biUnion]
    · have h2 : ∀ c ∈ τ.cycleFactorsFinset, c.support.card = 2 := by
        intro c hc
        have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        have hcx_ne : c x ≠ x := Equiv.Perm.mem_support.mp hx
        have hcx_mem : c x ∈ c.support := Equiv.Perm.mem_support.mpr fun h0 => hcx_ne (c.injective h0)
        have hccx : c (c x) = x := by
          rw [hsame _ hcx_mem, hsame _ hx, hinv]
        have hsub : c.support = {x, c x} := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hy
            obtain ⟨z, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
            have hinv_c : c * c = 1 := by
              ext w
              by_cases hw : w ∈ c.support
              · have hcw : c w ∈ c.support := Equiv.Perm.mem_support.mpr fun h0 =>
                  (Equiv.Perm.mem_support.mp hw) (c.injective h0)
                change c (c w) = w
                rw [hsame _ hcw, hsame _ hw, hinv]
              · have hcw : c w = w := Equiv.Perm.notMem_support.mp hw
                simp [Equiv.Perm.mul_apply, hcw]
            have hpow : ∀ n : ℤ, c ^ n = 1 ∨ c ^ n = c := by
              intro n
              have hdiv : n = n % 2 + 2 * (n / 2) := (Int.emod_add_mul_ediv n 2).symm
              rw [hdiv, zpow_add, zpow_mul]
              have hc2 : c ^ (2 : ℤ) = 1 := by simpa [sq] using hinv_c
              rw [hc2, one_zpow, mul_one]
              have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
              rcases hmod with h0 | h1
              · left; simp [h0]
              · right; simp [h1]
            rcases hpow z with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          · rintro (rfl | rfl)
            · exact hx
            · exact hcx_mem
        rw [hsub, Finset.card_pair hcx_ne.symm]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c1 hc1 c2 hc2 hne
      exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ hc1 hc2 hne).disjoint_support
  have hfix : (Finset.univ.filter fun x => τ x = x).card + τ.support.card = Fintype.card α := by
    have hcompl : (Finset.univ.filter fun x => τ x = x) = τ.supportᶜ := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hcompl, Finset.card_compl]
    have := Finset.card_le_univ τ.support; omega
  rw [numCycles_eq_fixed_add_cycleFactors]
  omega

lemma projE_cornerPerm {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    projE hE (cornerPerm hE p k) =
      ((pBar hE p hp_inv hp_anti).trans (nextBar hE)) (projE hE k) := by
  dsimp [cornerPerm]
  rw [projE_nextSide, projE_p]

lemma projE_cornerPerm_iter {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (n : ℕ) (k : Fin (2 * E)) :
    projE hE ((cornerPerm hE p)^[n] k) =
      ((pBar hE p hp_inv hp_anti).trans (nextBar hE))^[n] (projE hE k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, projE_cornerPerm]

lemma cornerPerm_antipode {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (k : Fin (2 * E)) :
    cornerPerm hE p (antipode hE k) = antipode hE (cornerPerm hE p k) := by
  dsimp [cornerPerm]
  rw [hp_anti]
  ext; dsimp [nextSide, antipode]
  have h1 : ((p k).1 + E) % (2 * E) + 1 ≡ (p k).1 + E + 1 [MOD 2 * E] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
  have h2 : ((p k).1 + 1) % (2 * E) + E ≡ (p k).1 + 1 + E [MOD 2 * E] :=
    Nat.ModEq.add_right E (Nat.mod_modEq _ _)
  have h3 : (p k).1 + E + 1 = (p k).1 + 1 + E := by omega
  change (((p k).1 + E) % (2 * E) + 1) % (2 * E) = (((p k).1 + 1) % (2 * E) + E) % (2 * E)
  exact h1.trans (by rw [h3]; exact h2.symm)

lemma cornerPerm_iter_antipode {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) (n : ℕ) (k : Fin (2 * E)) :
    (cornerPerm hE p)^[n] (antipode hE k) = antipode hE ((cornerPerm hE p)^[n] k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      cornerPerm_antipode hE p hp_anti, ih]

lemma numCycles_sigmaBar {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k)) :
    let σ := cornerPerm hE p
    let σBar := (pBar hE p hp_inv hp_anti).trans (nextBar hE)
    let fixedOrbs := (Finset.univ.image (orbitFinset σ)).filter
      fun S => S.image (antipode hE) = S
    2 * numCycles σBar = numCycles σ + fixedOrbs.card := by
  classical
  intro σ σBar fixedOrbs
  -- Map each orbit S of σ to S.image (projE hE), which is an orbit of σBar!
  have hmap_orb : ∀ k : Fin (2 * E),
      (orbitFinset σ k).image (projE hE) = orbitFinset σBar (projE hE k) := by
    intro k
    ext e
    simp only [Finset.mem_image, mem_orbitFinset]
    constructor
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (projE_cornerPerm_iter hE p hp_inv hp_anti n k).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨σ^[n] k, ⟨n, rfl⟩, projE_cornerPerm_iter hE p hp_inv hp_anti n k⟩
  let f : Finset (Fin (2 * E)) → Finset (Fin E) := fun S => S.image (projE hE)
  let O := Finset.univ.image (orbitFinset σ)
  let OBar := Finset.univ.image (orbitFinset σBar)
  have hf_img : O.image f = OBar := by
    ext T
    simp only [Finset.mem_image, O, OBar, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨projE hE k, (hmap_orb k).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨orbitFinset σ (liftE e), ⟨liftE e, rfl⟩, by dsimp [f]; rw [hmap_orb, projE_liftE]⟩
  -- For each S ∈ O, fiber of f(S) in O is {S, S.image (antipode hE)}!
  have hanti_orb : ∀ k, (orbitFinset σ k).image (antipode hE) = orbitFinset σ (antipode hE k) := by
    intro k; ext y; simp only [Finset.mem_image, mem_orbitFinset]
    constructor
    · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, cornerPerm_iter_antipode hE p hp_anti n k⟩
    · rintro ⟨n, rfl⟩
      exact ⟨σ^[n] k, ⟨n, rfl⟩, (cornerPerm_iter_antipode hE p hp_anti n k).symm⟩
  have hfiber : ∀ S ∈ O,
      O.filter (fun S' => f S' = f S) = {S, S.image (antipode hE)} := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
    ext S'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS', hfeq⟩
      rcases Finset.mem_image.mp hS' with ⟨k', _, rfl⟩
      have h1 : orbitFinset σBar (projE hE k') = orbitFinset σBar (projE hE k) := by
        simpa [f, hmap_orb] using hfeq
      obtain ⟨n, hn⟩ := orbitFinset_eq_iff.mp h1.symm
      rw [← projE_cornerPerm_iter hE p hp_inv hp_anti n k] at hn
      rcases (projE_eq_iff hE).mp hn with hEq | hEq
      · left; exact (orbitFinset_eq_iff.mpr ⟨n, hEq⟩).symm
      · right
        rw [hanti_orb]
        have hEq2 : σ^[n] (antipode hE k) = k' := by
          rw [cornerPerm_iter_antipode hE p hp_anti, hEq]
          exact (antipode hE).left_inv k'
        exact (orbitFinset_eq_iff.mpr ⟨n, hEq2⟩).symm
    · rintro (rfl | rfl)
      · exact ⟨hS, rfl⟩
      · refine ⟨Finset.mem_image.mpr ⟨antipode hE k, Finset.mem_univ _, (hanti_orb k).symm⟩, ?_⟩
        rw [hanti_orb]
        dsimp [f]
        rw [hmap_orb, hmap_orb, projE_antipode]
  -- Count fibers via sum of fiber sizes: ∑_{T ∈ OBar} |fiber T| = |O|
  -- Wait: for T = f S, |fiber T| = 1 if S ∈ fixedOrbs, else 2!
  -- Actually even simpler: split O into fixedOrbs and O \ fixedOrbs!
  -- On fixedOrbs, f is injective; on O \ fixedOrbs, f is 2-to-1; images are disjoint!
  let nonFixed := O \ fixedOrbs
  have hdisj : Disjoint (fixedOrbs.image f) (nonFixed.image f) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT1 with ⟨S1, hS1, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨S2, hS2, hfeq⟩
    have hS1O : S1 ∈ O := (Finset.mem_filter.mp hS1).1
    have hS1fix : S1.image (antipode hE) = S1 := (Finset.mem_filter.mp hS1).2
    have hS2O : S2 ∈ O := (Finset.mem_sdiff.mp hS2).1
    have hS2not : S2 ∉ fixedOrbs := (Finset.mem_sdiff.mp hS2).2
    have hmem : S2 ∈ O.filter (fun S' => f S' = f S1) := Finset.mem_filter.mpr ⟨hS2O, hfeq⟩
    rw [hfiber S1 hS1O, hS1fix] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
    exact hS2not (hmem ▸ hS1)
  have hunion : OBar = fixedOrbs.image f ∪ nonFixed.image f := by
    rw [← Finset.image_union, ← hf_img]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ O)).symm
  have hcard_fix : (fixedOrbs.image f).card = fixedOrbs.card := by
    apply Finset.card_image_of_injOn
    intro S1 hS1 S2 hS2 hfeq
    have hS1O : S1 ∈ O := (Finset.mem_filter.mp hS1).1
    have hS1fix : S1.image (antipode hE) = S1 := (Finset.mem_filter.mp hS1).2
    have hS2O : S2 ∈ O := (Finset.mem_filter.mp hS2).1
    have hmem : S2 ∈ O.filter (fun S' => f S' = f S1) := Finset.mem_filter.mpr ⟨hS2O, hfeq.symm⟩
    rw [hfiber S1 hS1O, hS1fix] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
    exact hmem.symm
  have hcard_nonfix : 2 * (nonFixed.image f).card = nonFixed.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := nonFixed) (t := nonFixed.image f)
      (fun x hx => Finset.mem_image_of_mem f hx)
    rw [hsum]
    have h2 : ∀ T ∈ nonFixed.image f, (nonFixed.filter fun S => f S = T).card = 2 := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      have hSO : S ∈ O := (Finset.mem_sdiff.mp hS).1
      have hSnot : S.image (antipode hE) ≠ S := fun heq =>
        (Finset.mem_sdiff.mp hS).2 (Finset.mem_filter.mpr ⟨hSO, heq⟩)
      have hsub : nonFixed.filter (fun S' => f S' = f S) = {S, S.image (antipode hE)} := by
        ext S'
        constructor
        · intro h
          have h1 : S' ∈ O.filter (fun S' => f S' = f S) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,
              (Finset.mem_filter.mp h).2⟩
          rwa [hfiber S hSO] at h1
        · intro h
          have h1 : S' ∈ O.filter (fun S' => f S' = f S) := by rwa [hfiber S hSO]
          have hS'O := (Finset.mem_filter.mp h1).1
          have hf' := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hS'O, ?_⟩, hf'⟩
          intro hfix
          rcases Finset.mem_insert.mp h with rfl | hEq
          · exact hSnot (Finset.mem_filter.mp hfix).2
          · rw [Finset.mem_singleton] at hEq
            subst hEq
            have hanti2 : (S.image (antipode hE)).image (antipode hE) = S := by
              rw [Finset.image_image]
              have hcomp : (antipode hE) ∘ (antipode hE) = id := by
                funext x; exact (antipode hE).left_inv x
              rw [hcomp, Finset.image_id]
            exact hSnot ((Finset.mem_filter.mp hfix).2.symm.trans hanti2)
      rw [hsub, Finset.card_pair hSnot.symm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hO_split : fixedOrbs.card + nonFixed.card = O.card := by
    have h1 : nonFixed.card + fixedOrbs.card = O.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ O)
    omega
  change 2 * OBar.card = O.card + fixedOrbs.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, hcard_fix, hcard_nonfix]
  omega

/-- The 6-line antipodal parity theorem: if `f_E + f_V = 1`, then `4 ∣ (E + 1 - V)` (in `ℤ`). -/
theorem antipodal_parity_dvd_four {E : ℕ} (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E)))
    (hp_inv : ∀ k, p (p k) = k) (hp_fix : ∀ k, p k ≠ k)
    (hp_anti : ∀ k, p (antipode hE k) = antipode hE (p k))
    (hone : HasOneAntipodalFixed hE p) :
    (4 : ℤ) ∣ ((E : ℤ) + 1 - (numCycles (cornerPerm hE p) : ℤ)) := by
  classical
  let σ := cornerPerm hE p
  let pb := pBar hE p hp_inv hp_anti
  let nb := nextBar hE
  let σb := pb.trans nb
  have hsign_eq : Equiv.Perm.sign σb = Equiv.Perm.sign pb * Equiv.Perm.sign nb := by
    change Equiv.Perm.sign (nb * pb) = Equiv.Perm.sign pb * Equiv.Perm.sign nb
    rw [map_mul, mul_comm]
  rw [sign_eq_neg_one_pow_sub_numCycles σb,
      sign_eq_neg_one_pow_sub_numCycles pb,
      sign_eq_neg_one_pow_sub_numCycles nb,
      Fintype.card_fin, nextBar_numCycles hE, ← pow_add] at hsign_eq
  -- (-1)^a = (-1)^b ↔ (2 : ℤ) ∣ (a - b)
  have hpar : (E - numCycles σb) % 2 = ((E - numCycles pb) + (E - 1)) % 2 := by
    have hcast : ((-1 : ℤ) ^ (E - numCycles σb)) = (-1 : ℤ) ^ ((E - numCycles pb) + (E - 1)) := by
      have := congrArg (Units.val : ℤˣ → ℤ) hsign_eq
      simpa using this
    by_cases h1 : Even (E - numCycles σb) <;> by_cases h2 : Even ((E - numCycles pb) + (E - 1))
    · rw [Nat.even_iff.mp h1, Nat.even_iff.mp h2]
    · rw [h1.neg_one_pow, (Nat.not_even_iff_odd.mp h2).neg_one_pow] at hcast; omega
    · rw [(Nat.not_even_iff_odd.mp h1).neg_one_pow, h2.neg_one_pow] at hcast; omega
    · rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h1),
          Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h2)]
  have hpb := involution_numCycles pb (pBar_involution hE p hp_inv hp_anti)
  rw [Fintype.card_fin] at hpb
  have hσb := numCycles_sigmaBar hE p hp_inv hp_anti
  have hle_σb : numCycles σb ≤ E := by
    have : numCycles σb ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
    simpa using this
  have hle_pb : numCycles pb ≤ E := by
    have : numCycles pb ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
    simpa using this
  -- Compute fixed-point counts f_E and f_V from hone
  let fE_set := Finset.univ.filter fun e : Fin E => pb e = e
  let fV_set := (Finset.univ.image (orbitFinset σ)).filter fun S => S.image (antipode hE) = S
  have hsum_f : fE_set.card + fV_set.card = 1 := by
    rcases hone with ⟨⟨e0, he0, he0_uniq⟩, hnoV⟩ | ⟨hnoE, ⟨k0, hk0_anti, hk0_uniq⟩⟩
    · have hfE : fE_set.card = 1 := by
        have : fE_set = {e0} := by
          ext e
          simp only [fE_set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [pBar_fix_iff hE p hp_inv hp_fix hp_anti]
          exact ⟨fun h => he0_uniq e h, fun h => h ▸ he0⟩
        rw [this, Finset.card_singleton]
      have hfV : fV_set.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hfix
        rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩
        have hmem : antipode hE k ∈ orbitFinset σ k := by
          rw [← hfix]
          exact Finset.mem_image_of_mem (antipode hE) (self_mem_orbitFinset σ k)
        rcases mem_orbitFinset.mp hmem with ⟨n, hn⟩
        exact hnoV k n hn
      omega
    · have hfE : fE_set.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ hfix
        rw [pBar_fix_iff hE p hp_inv hp_fix hp_anti] at hfix
        exact hnoE (liftE e) hfix
      have hfV : fV_set.card = 1 := by
        have : fV_set = {orbitFinset σ k0} := by
          ext S
          simp only [fV_set, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨k, rfl⟩, hfix⟩
            have hmem : antipode hE k ∈ orbitFinset σ k := by
              rw [← hfix]; exact Finset.mem_image_of_mem _ (self_mem_orbitFinset σ k)
            obtain ⟨m, hm⟩ := hk0_uniq k (mem_orbitFinset.mp hmem)
            exact (orbitFinset_eq_iff.mpr ⟨m, hm⟩).symm
          · rintro rfl
            refine ⟨⟨k0, rfl⟩, ?_⟩
            have hanti_orb : (orbitFinset σ k0).image (antipode hE) =
                orbitFinset σ (antipode hE k0) := by
              ext y; simp only [Finset.mem_image, mem_orbitFinset]
              constructor
              · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
                exact ⟨n, cornerPerm_iter_antipode hE p hp_anti n k0⟩
              · rintro ⟨n, rfl⟩
                exact ⟨σ^[n] k0, ⟨n, rfl⟩, (cornerPerm_iter_antipode hE p hp_anti n k0).symm⟩
            rw [hanti_orb]
            exact (orbitFinset_eq_iff.mpr hk0_anti).symm
        rw [this, Finset.card_singleton]
      omega
  change 2 * numCycles pb = E + fE_set.card at hpb
  change 2 * numCycles σb = numCycles σ + fV_set.card at hσb
  change (4 : ℤ) ∣ ((E : ℤ) + 1 - (numCycles σ : ℤ))
  have hdiff_even : (2 : ℤ) ∣ (((E : ℤ) - numCycles σb) - (((E : ℤ) - numCycles pb) + ((E : ℤ) - 1))) := by
    omega
  obtain ⟨t, ht⟩ := hdiff_even
  have hcases : (fE_set.card = 1 ∧ fV_set.card = 0) ∨ (fE_set.card = 0 ∧ fV_set.card = 1) := by
    omega
  rcases hcases with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · refine ⟨1 - (numCycles σb : ℤ) - t, by omega⟩
  · refine ⟨t + (numCycles pb : ℤ), by omega⟩

end AntipodalParity

/-! ### Part 2: Ribbon Presentations and Move 1 (Cycle Merging) -/

section RibbonMerge

def IsSingleCycle {α : Type*} (c : Equiv.Perm α) : Prop :=
  ∀ x y : α, ∃ n : ℕ, c^[n] x = y

def ribbonRels {α : Type*} (p σ : Equiv.Perm α) : Set (FreeGroup α) :=
  { w | (∃ k : α, w = FreeGroup.of k * FreeGroup.of (p k)) ∨
        (∃ k : α, w = cycleWord σ k) }

abbrev RibbonGroup {α : Type*} (p σ : Equiv.Perm α) :=
  PresentedGroup (ribbonRels p σ)

lemma nextSide_isSingleCycle {E : ℕ} (hE : 1 ≤ E) : IsSingleCycle (nextSide hE) := by
  have hiter : ∀ (n : ℕ) (k : Fin (2 * E)), ((nextSide hE)^[n] k).1 = (k.1 + n) % (2 * E) := by
    intro n
    induction n with
    | zero => intro k; simp [Nat.mod_eq_of_lt k.2]
    | succ n ih =>
      intro k
      rw [Function.iterate_succ_apply']
      change (((nextSide hE)^[n] k).1 + 1) % (2 * E) = (k.1 + (n + 1)) % (2 * E)
      rw [ih k, Nat.mod_add_mod, add_assoc]
  intro x y
  refine ⟨(y.1 + 2 * E - x.1) % (2 * E), ?_⟩
  ext
  rw [hiter]
  have hx := x.2; have hy := y.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : x.1 + (y.1 + 2 * E - x.1) = y.1 + 2 * E := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

lemma minimalPeriod_eq_card_orbitFinset {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ x = (orbitFinset σ x).card := by
  classical
  have hper : Function.IsPeriodicPt σ (Function.minimalPeriod σ x) x :=
    Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  set m := Function.minimalPeriod σ x
  have himg : orbitFinset σ x = Finset.univ.image (fun i : Fin m => σ^[i.1] x) := by
    ext y
    rw [mem_orbitFinset, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨⟨n % m, Nat.mod_lt n hpos⟩, Finset.mem_univ _, ?_⟩
      have hdiv : n = n % m + (n / m) * m := by
        have := Nat.div_add_mod n m; ring_nf at this ⊢; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / m)]
    · rintro ⟨i, _, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij

lemma minimalPeriod_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset, orbitFinset_apply]

lemma minimalPeriod_iterate {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) (n : ℕ) :
    Function.minimalPeriod σ (σ^[n] x) = Function.minimalPeriod σ x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', minimalPeriod_apply, ih]

lemma list_prod_rotate_eq_one_iff {G : Type*} [Group G] (L₁ L₂ : List G) :
    (L₁ ++ L₂).prod = 1 ↔ (L₂ ++ L₁).prod = 1 := by
  rw [List.prod_append, List.prod_append]
  constructor <;> intro h
  · have h2 : L₂.prod = L₁.prod⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [h2, inv_mul_cancel]
  · have h1 : L₁.prod = L₂.prod⁻¹ := eq_inv_of_mul_eq_one_right h
    rw [h1, inv_mul_cancel]

lemma cycleWord_map_succ_eq_one {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
    (f : α → G) (σ : Equiv.Perm α) (x : α)
    (h : FreeGroup.lift f (cycleWord σ x) = 1) :
    FreeGroup.lift f (cycleWord σ (σ x)) = 1 := by
  have hper : σ^[Function.minimalPeriod σ x] x = x :=
    Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  have hm_eq : Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := minimalPeriod_apply σ x
  have hlift : ∀ y m (hm : Function.minimalPeriod σ y = m),
      FreeGroup.lift f (cycleWord σ y) = (List.ofFn fun i : Fin m => f (σ^[i.1] y)).prod := by
    intro y m hm
    unfold cycleWord
    rw [map_list_prod, List.map_ofFn]
    subst hm
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => by simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Function.minimalPeriod σ x ≠ 0)
  rw [hlift x (k + 1) hk] at h
  rw [hlift (σ x) (k + 1) (hm_eq.trans hk)]
  have h1 : (List.ofFn fun i : Fin (k + 1) => f (σ^[i.1] x)) =
      [f x] ++ (List.ofFn fun i : Fin k => f (σ^[i.1 + 1] x)) := by
    rw [List.ofFn_succ]
    simp [Function.iterate_succ_apply']
  have h2 : (List.ofFn fun i : Fin (k + 1) => f (σ^[i.1] (σ x))) =
      (List.ofFn fun i : Fin k => f (σ^[i.1 + 1] x)) ++ [f x] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; exact hik)]
        simp only [List.getElem_ofFn]
        rw [← Function.iterate_succ_apply (⇑σ) i x]
      · have hieq : i = k := by simp at h1; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        rw [← Function.iterate_succ_apply (⇑σ) i x, ← hk, hper]
  rw [h1] at h
  rw [h2]
  exact (list_prod_rotate_eq_one_iff _ _).mp h

lemma cycleWord_map_iterate_eq_one {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
    (f : α → G) (σ : Equiv.Perm α) (x : α) (n : ℕ)
    (h : FreeGroup.lift f (cycleWord σ x) = 1) :
    FreeGroup.lift f (cycleWord σ (σ^[n] x)) = 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cycleWord_map_succ_eq_one f σ _ ih

lemma exists_cross_edge_of_two_le_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hsingle : IsSingleCycle (p.trans σ)) (hV : 2 ≤ numCycles σ) :
    ∃ x : α, p x ∉ orbitFinset σ x := by
  by_contra hall
  push_neg at hall
  -- Every x has p x in its σ-orbit, so σ (p x) is in its σ-orbit, so p.trans σ preserves σ-orbits!
  have hstep : ∀ x : α, (p.trans σ) x ∈ orbitFinset σ x := by
    intro x
    have hx := hall x
    obtain ⟨n, hn⟩ := mem_orbitFinset.mp hx
    exact mem_orbitFinset.mpr ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; rfl⟩
  have hiter : ∀ (n : ℕ) (x : α), (p.trans σ)^[n] x ∈ orbitFinset σ x := by
    intro n
    induction n with
    | zero => intro x; exact self_mem_orbitFinset σ x
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      have h1 := ih ((p.trans σ) x)
      rw [← orbitFinset_eq_of_mem (hstep x)] at h1
      exact h1
  -- Since numCycles σ ≥ 2, there exist x, y with different σ-orbits
  have hcard : 1 < (Finset.univ.image (orbitFinset σ)).card := by unfold numCycles at hV; omega
  obtain ⟨S1, hS1, S2, hS2, hne⟩ := Finset.one_lt_card.mp hcard
  rcases Finset.mem_image.mp hS1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hS2 with ⟨y, _, rfl⟩
  obtain ⟨n, hn⟩ := hsingle x y
  have hy : y ∈ orbitFinset σ x := hn ▸ hiter n x
  exact hne (orbitFinset_eq_of_mem hy)

/-- First-return map of a single cycle `c` on `α` (with `4 ≤ |α|`) to `α \ {x, y}` (`x ≠ y`). -/
def firstReturn2 {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α) :
    Equiv.Perm { z : α // z ≠ x ∧ z ≠ y } := by
  -- Helper: if c z ∉ S and c (c z) ∉ S, then c (c (c z)) ∈ S!
  have h3 : ∀ z : α, z ≠ x → z ≠ y →
      (c z ≠ x ∧ c z ≠ y) ∨ (c (c z) ≠ x ∧ c (c z) ≠ y) ∨ (c (c (c z)) ≠ x ∧ c (c (c z)) ≠ y) := by
    intro z hzx hzy
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2, h3⟩
    -- c z ∈ {x, y}, c^2 z ∈ {x, y}, c^3 z ∈ {x, y}: by pigeonhole two of c z, c^2 z, c^3 z are equal!
    have hcz : c z = x ∨ c z = y := if hx : c z = x then Or.inl hx else Or.inr (h1 hx)
    have hccz : c (c z) = x ∨ c (c z) = y := if hx : c (c z) = x then Or.inl hx else Or.inr (h2 hx)
    have hcccz : c (c (c z)) = x ∨ c (c (c z)) = y :=
      if hx : c (c (c z)) = x then Or.inl hx else Or.inr (h3 hx)
    have hper2 : c (c (c z)) = c z ∨ c (c z) = c z ∨ c (c (c z)) = c (c z) := by
      rcases hcz with hA | hA <;> rcases hccz with hB | hB <;> rcases hcccz with hC | hC <;>
        first
        | exact Or.inl (hC.trans hA.symm)
        | exact Or.inr (Or.inl (hB.trans hA.symm))
        | exact Or.inr (Or.inr (hC.trans hB.symm))
    have hsmall : ∀ w : α, w ∈ ({z, c z, c (c z)} : Finset α) := by
      intro w
      obtain ⟨n, rfl⟩ := hsingle z w
      have hmem_n : ∀ m : ℕ, c^[m] z ∈ ({z, c z, c (c z)} : Finset α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with h | h | h
          · right; left; rw [h]
          · right; right; rw [h]
          · rw [h]
            rcases hper2 with hA | hA | hA
            · right; left; exact hA
            · right; left; exact (congrArg c hA).trans hA
            · right; right; exact hA
      exact hmem_n n
    have hle : Fintype.card α ≤ 3 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({z, c z, c (c z)} : Finset α).card :=
            Finset.card_le_card (fun w _ => hsmall w)
        _ ≤ 3 := by
            calc ({z, c z, c (c z)} : Finset α).card
                ≤ ({c z, c (c z)} : Finset α).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c (c z)} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le (c z) {c (c z)}]
              _ = 3 := by simp
    omega
  have hsingle_symm : IsSingleCycle c.symm := by
    intro a b
    obtain ⟨n, hn⟩ := hsingle b a
    refine ⟨n, ?_⟩
    have hiter_symm : ∀ m u, c.symm^[m] (c^[m] u) = u := by
      intro m
      induction m with
      | zero => intro u; rfl
      | succ m ih =>
        intro u
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', c.symm_apply_apply, ih]
    rw [← hn, hiter_symm]
  have h3_inv : ∀ z : α, z ≠ x → z ≠ y →
      (c.symm z ≠ x ∧ c.symm z ≠ y) ∨
      (c.symm (c.symm z) ≠ x ∧ c.symm (c.symm z) ≠ y) ∨
      (c.symm (c.symm (c.symm z)) ≠ x ∧ c.symm (c.symm (c.symm z)) ≠ y) := by
    intro z hzx hzy
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2, h3⟩
    have hcz : c.symm z = x ∨ c.symm z = y :=
      if hx : c.symm z = x then Or.inl hx else Or.inr (h1 hx)
    have hccz : c.symm (c.symm z) = x ∨ c.symm (c.symm z) = y :=
      if hx : c.symm (c.symm z) = x then Or.inl hx else Or.inr (h2 hx)
    have hcccz : c.symm (c.symm (c.symm z)) = x ∨ c.symm (c.symm (c.symm z)) = y :=
      if hx : c.symm (c.symm (c.symm z)) = x then Or.inl hx else Or.inr (h3 hx)
    have hper2 : c.symm (c.symm (c.symm z)) = c.symm z ∨
        c.symm (c.symm z) = c.symm z ∨ c.symm (c.symm (c.symm z)) = c.symm (c.symm z) := by
      rcases hcz with hA | hA <;> rcases hccz with hB | hB <;> rcases hcccz with hC | hC <;>
        first
        | exact Or.inl (hC.trans hA.symm)
        | exact Or.inr (Or.inl (hB.trans hA.symm))
        | exact Or.inr (Or.inr (hC.trans hB.symm))
    have hsmall : ∀ w : α, w ∈ ({z, c.symm z, c.symm (c.symm z)} : Finset α) := by
      intro w
      obtain ⟨n, rfl⟩ := hsingle_symm z w
      have hmem_n : ∀ m : ℕ, c.symm^[m] z ∈ ({z, c.symm z, c.symm (c.symm z)} : Finset α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with h | h | h
          · right; left; rw [h]
          · right; right; rw [h]
          · rw [h]
            rcases hper2 with hA | hA | hA
            · right; left; exact hA
            · right; left; exact (congrArg c.symm hA).trans hA
            · right; right; exact hA
      exact hmem_n n
    have hle : Fintype.card α ≤ 3 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({z, c.symm z, c.symm (c.symm z)} : Finset α).card :=
            Finset.card_le_card (fun w _ => hsmall w)
        _ ≤ 3 := by
            calc ({z, c.symm z, c.symm (c.symm z)} : Finset α).card
                ≤ ({c.symm z, c.symm (c.symm z)} : Finset α).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c.symm (c.symm z)} : Finset α).card + 1 + 1 := by
                  linarith [Finset.card_insert_le (c.symm z) {c.symm (c.symm z)}]
              _ = 3 := by simp
    omega
  exact
  { toFun := fun z =>
      if h1 : c z.1 ≠ x ∧ c z.1 ≠ y then ⟨c z.1, h1⟩
      else if h2 : c (c z.1) ≠ x ∧ c (c z.1) ≠ y then ⟨c (c z.1), h2⟩
      else ⟨c (c (c z.1)), by
        rcases h3 z.1 z.2.1 z.2.2 with ha | hb | hc
        · exact absurd ha h1
        · exact absurd hb h2
        · exact hc⟩
    invFun := fun z =>
      if h1 : c.symm z.1 ≠ x ∧ c.symm z.1 ≠ y then ⟨c.symm z.1, h1⟩
      else if h2 : c.symm (c.symm z.1) ≠ x ∧ c.symm (c.symm z.1) ≠ y then ⟨c.symm (c.symm z.1), h2⟩
      else ⟨c.symm (c.symm (c.symm z.1)), by
        rcases h3_inv z.1 z.2.1 z.2.2 with ha | hb | hc
        · exact absurd ha h1
        · exact absurd hb h2
        · exact hc⟩
    left_inv := fun z => by
      ext; dsimp
      by_cases h1 : c z.1 ≠ x ∧ c z.1 ≠ y
      · simp [h1, Equiv.symm_apply_apply, z.2.1, z.2.2]
      · by_cases h2 : c (c z.1) ≠ x ∧ c (c z.1) ≠ y
        · simp [h1, h2, Equiv.symm_apply_apply, z.2.1, z.2.2]
        · simp [h1, h2, Equiv.symm_apply_apply, z.2.1, z.2.2]
    right_inv := fun z => by
      ext; dsimp
      by_cases h1 : c.symm z.1 ≠ x ∧ c.symm z.1 ≠ y
      · simp [h1, Equiv.apply_symm_apply, z.2.1, z.2.2]
      · by_cases h2 : c.symm (c.symm z.1) ≠ x ∧ c.symm (c.symm z.1) ≠ y
        · simp [h1, h2, Equiv.apply_symm_apply, z.2.1, z.2.2]
        · simp [h1, h2, Equiv.apply_symm_apply, z.2.1, z.2.2] }

lemma firstReturn2_isSingleCycle {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α) :
    IsSingleCycle (firstReturn2 c hsingle x y hxy hcard) := by
  set c' := firstReturn2 c hsingle x y hxy hcard
  have hstep : ∀ z : {z : α // z ≠ x ∧ z ≠ y},
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → c^[j] z.1 = x ∨ c^[j] z.1 = y := by
    intro z
    dsimp [c', firstReturn2]
    split_ifs with h1 h2
    · exact ⟨1, le_rfl, by omega, rfl, fun j hj1 hj2 => by omega⟩
    · refine ⟨2, by omega, by omega, rfl, fun j hj1 hj2 => ?_⟩
      have hj : j = 1 := by omega
      subst hj; dsimp; by_contra h; push_neg at h; exact h1 h
    · refine ⟨3, by omega, by omega, rfl, fun j hj1 hj2 => ?_⟩
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · dsimp; by_contra h; push_neg at h; exact h1 h
      · dsimp; by_contra h; push_neg at h; exact h2 h
  -- Strong induction on n: if c^[n] a.1 = b.1 then ∃ m, c'^[m] a = b
  have hind : ∀ (n : ℕ) (a b : {z : α // z ≠ x ∧ z ≠ y}), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, _, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          push_neg at hlt
          have hbad := hskip n (by omega) hlt
          rw [hnab] at hbad
          rcases hbad with hbx | hby
          · exact b.2.1 hbx
          · exact b.2.2 hby
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

end RibbonMerge

/-! ### Part 2B: Move 1 — Cycle Merging and Reduction to Single-Cycle Ribbon -/

section RibbonMergeStep

lemma isSingleCycle_of_firstReturn {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (P : α → Prop) (c' : Equiv.Perm { z : α // P z })
    (hstep : ∀ z : { z : α // P z }, ∃ k : ℕ, 1 ≤ k ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] z.1)) :
    IsSingleCycle c' := by
  have hind : ∀ (n : ℕ) (a b : { z : α // P z }), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          have hlt' : n < k := by omega
          exact hskip n (by omega) hlt' (hnab ▸ b.2)
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

lemma firstReturn2_val {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (x y : α) (hxy : x ≠ y) (hcard : 4 ≤ Fintype.card α)
    (z : { z : α // z ≠ x ∧ z ≠ y }) :
    (firstReturn2 c hsingle x y hxy hcard z).1 =
      if c z.1 ≠ x ∧ c z.1 ≠ y then c z.1
      else if c (c z.1) ≠ x ∧ c (c z.1) ≠ y then c (c z.1)
      else c (c (c z.1)) := by
  dsimp [firstReturn2]
  split_ifs <;> rfl

lemma ribbon_merge_step {α : Type u} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hV : 2 ≤ numCycles σ)
    (hcard : 4 ≤ Fintype.card α) :
    ∃ (α' : Type u) (_ : Fintype α') (_ : DecidableEq α') (p' σ' : Equiv.Perm α'),
      Fintype.card α' + 2 = Fintype.card α ∧
      numCycles σ' + 1 = numCycles σ ∧
      (∀ z, p' (p' z) = z) ∧ (∀ z, p' z ≠ z) ∧
      IsSingleCycle (p'.trans σ') ∧
      Nonempty (RibbonGroup p σ ≃* RibbonGroup p' σ') := by
  classical
  obtain ⟨x, hx_not_orb⟩ := exists_cross_edge_of_two_le_numCycles p σ hsingle hV
  have hpx_ne : x ≠ p x := (hp_fix x).symm
  let α' := { z : α // z ≠ x ∧ z ≠ p x }
  let p' : Equiv.Perm α' :=
    { toFun := fun z => ⟨p z.1, fun h => z.2.2 (by rw [← hp_inv z.1, h]),
                                fun h => z.2.1 (by rw [← hp_inv z.1, h, hp_inv])⟩
      invFun := fun z => ⟨p z.1, fun h => z.2.2 (by rw [← hp_inv z.1, h]),
                                 fun h => z.2.1 (by rw [← hp_inv z.1, h, hp_inv])⟩
      left_inv := fun z => Subtype.ext (hp_inv z.1)
      right_inv := fun z => Subtype.ext (hp_inv z.1) }
  let c := p.trans σ
  let c' := firstReturn2 c hsingle x (p x) hpx_ne hcard
  let σ' : Equiv.Perm α' := p'.trans c'
  have hcard' : Fintype.card α' + 2 = Fintype.card α := by
    have h1 : Fintype.card α' = (Finset.univ.filter fun z : α => z ≠ x ∧ z ≠ p x).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun z : α => z ≠ x ∧ z ≠ p x) = (Finset.univ : Finset α) \ {x, p x} := by
      ext z; simp [not_or]
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, p x} : Finset α))
    rw [Finset.card_pair hpx_ne] at h3
    rw [h1, h2]; simpa using h3
  have hp'_inv : ∀ z : α', p' (p' z) = z := fun z => Subtype.ext (hp_inv z.1)
  have hp'_fix : ∀ z : α', p' z ≠ z := fun z h => hp_fix z.1 (congrArg Subtype.val h)
  have hc'_single : IsSingleCycle (p'.trans σ') := by
    have heq : p'.trans σ' = c' := by
      ext z; dsimp [σ']; rw [hp'_inv]
    rw [heq]
    exact firstReturn2_isSingleCycle c hsingle x (p x) hpx_ne hcard
  -- Basic facts about σ x and σ (p x)
  have hσx_ne_px : σ x ≠ p x := fun h => hx_not_orb (mem_orbitFinset.mpr ⟨1, h⟩)
  have hσpx_ne_x : σ (p x) ≠ x := fun h =>
    hx_not_orb (orbitFinset_symm (mem_orbitFinset.mpr ⟨1, h⟩))
  have hnot_both_fix : ¬ (σ x = x ∧ σ (p x) = p x) := by
    rintro ⟨h1, h2⟩
    have hc_inv : ∀ n : ℕ, c^[n] x = x ∨ c^[n] x = p x := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h]; dsimp [c]; exact h2
        · left; rw [h]; dsimp [c]; rw [hp_inv]; exact h1
    have hle : Fintype.card α ≤ 2 := by
      calc Fintype.card α = (Finset.univ : Finset α).card := rfl
        _ ≤ ({x, p x} : Finset α).card := Finset.card_le_card fun w _ => by
            obtain ⟨n, rfl⟩ := hsingle x w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hc_inv n
        _ = 2 := Finset.card_pair hpx_ne
    omega
  -- Clean case lemmas for σ'
  have hcpz_eq : ∀ z : α', c (p z.1) = σ z.1 := fun z => by dsimp [c]; rw [hp_inv]
  have hcx_eq : c x = σ (p x) := rfl
  have hcpx_eq : c (p x) = σ x := by dsimp [c]; rw [hp_inv]
  have hσ'_normal : ∀ z : α', σ z.1 ≠ x → σ z.1 ≠ p x → (σ' z).1 = σ z.1 := by
    intro z h1 h2
    change (c' (p' z)).1 = σ z.1
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1) else _) = σ z.1
    rw [hcpz_eq z, if_pos ⟨h1, h2⟩]
  have hσ'_to_x : ∀ z : α', σ z.1 = x →
      (σ' z).1 = if σ (p x) ≠ p x then σ (p x) else σ x := by
    intro z h1
    change (c' (p' z)).1 = _
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1)
      else if c (c (p z.1)) ≠ x ∧ c (c (p z.1)) ≠ p x then c (c (p z.1))
      else c (c (c (p z.1)))) = _
    rw [hcpz_eq z, h1]
    have hnot1 : ¬ (x ≠ x ∧ x ≠ p x) := fun h => h.1 rfl
    rw [if_neg hnot1, hcx_eq]
    by_cases hpx : σ (p x) ≠ p x
    · rw [if_pos ⟨hσpx_ne_x, hpx⟩, if_pos hpx]
    · have hpx' : σ (p x) = p x := not_not.mp hpx
      rw [if_neg (fun h => h.2 hpx'), if_neg hpx, hpx', hcpx_eq]
  have hσ'_to_px : ∀ z : α', σ z.1 = p x →
      (σ' z).1 = if σ x ≠ x then σ x else σ (p x) := by
    intro z h1
    change (c' (p' z)).1 = _
    rw [firstReturn2_val]
    change (if c (p z.1) ≠ x ∧ c (p z.1) ≠ p x then c (p z.1)
      else if c (c (p z.1)) ≠ x ∧ c (c (p z.1)) ≠ p x then c (c (p z.1))
      else c (c (c (p z.1)))) = _
    rw [hcpz_eq z, h1]
    have hnot1 : ¬ (p x ≠ x ∧ p x ≠ p x) := fun h => h.2 rfl
    rw [if_neg hnot1, hcpx_eq]
    by_cases hx : σ x ≠ x
    · rw [if_pos ⟨hx, hσx_ne_px⟩, if_pos hx]
    · have hx' : σ x = x := not_not.mp hx
      rw [if_neg (fun h => h.1 hx'), if_neg hx, hx', hcx_eq]
  -- Disjointness of σ-orbits of x and p x
  have horb_disj : Disjoint (orbitFinset σ x) (orbitFinset σ (p x)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := orbitFinset_eq_of_mem hz1
    have h2 := orbitFinset_eq_of_mem hz2
    have heq : orbitFinset σ x = orbitFinset σ (p x) := h1.trans h2.symm
    exact hx_not_orb (heq ▸ self_mem_orbitFinset σ (p x))
  -- Build lists A and B of remaining elements in orbit(x) and orbit(p x)
  set mx := Function.minimalPeriod σ x
  set mpx := Function.minimalPeriod σ (p x)
  have hmx_pos : 0 < mx := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)
  have hmpx_pos : 0 < mpx := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ (p x))
  have hper_x : σ^[mx] x = x := Function.isPeriodicPt_minimalPeriod (⇑σ) x
  have hper_px : σ^[mpx] (p x) = p x := Function.isPeriodicPt_minimalPeriod (⇑σ) (p x)
  have hmem_A : ∀ i : Fin (mx - 1), σ^[i.1 + 1] x ≠ x ∧ σ^[i.1 + 1] x ≠ p x := by
    intro i
    refine ⟨?_, ?_⟩
    · intro h
      have hlt : i.1 + 1 < mx := by omega
      have h0 : σ^[0] x = x := rfl
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x) hlt hmx_pos (h.trans h0.symm)
      omega
    · intro h
      exact hx_not_orb (mem_orbitFinset.mpr ⟨i.1 + 1, h⟩)
  have hmem_B : ∀ i : Fin (mpx - 1), σ^[i.1 + 1] (p x) ≠ x ∧ σ^[i.1 + 1] (p x) ≠ p x := by
    intro i
    refine ⟨?_, ?_⟩
    · intro h
      exact Finset.disjoint_left.mp horb_disj (self_mem_orbitFinset σ x) (mem_orbitFinset.mpr ⟨i.1 + 1, h⟩)
    · intro h
      have hlt : i.1 + 1 < mpx := by omega
      have h0 : σ^[0] (p x) = p x := rfl
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := p x) hlt hmpx_pos (h.trans h0.symm)
      omega
  let A : List α' := List.ofFn fun i : Fin (mx - 1) => ⟨σ^[i.1 + 1] x, hmem_A i⟩
  let B : List α' := List.ofFn fun i : Fin (mpx - 1) => ⟨σ^[i.1 + 1] (p x), hmem_B i⟩
  let AB : List α' := A ++ B
  have hAB_len : AB.length = (mx - 1) + (mpx - 1) := by simp [AB, A, B]
  have hAB_pos : 0 < AB.length := by
    rw [hAB_len]
    by_contra h0
    have hmx1 : mx = 1 := by omega
    have hmpx1 : mpx = 1 := by omega
    have hx1 : σ x = x := by simpa [hmx1] using hper_x
    have hpx1 : σ (p x) = p x := by simpa [hmpx1] using hper_px
    exact hnot_both_fix ⟨hx1, hpx1⟩
  -- Key property of AB: cyclic successor under σ' moves index i to (i + 1) % AB.length!
  have hAB_succ : ∀ (i : ℕ) (hi : i < AB.length),
      σ' AB[i] = AB[(i + 1) % AB.length]'(Nat.mod_lt _ hAB_pos) := by
    intro i hi
    ext
    have hAlen : A.length = mx - 1 := by simp [A]
    have hBlen : B.length = mpx - 1 := by simp [B]
    by_cases hiA : i < A.length
    · have hget : AB[i].1 = σ^[i + 1] x := by
        rw [List.getElem_append_left hiA]; simp [A]
      by_cases hlastA : i + 1 < A.length
      · have hne : σ (AB[i].1) ≠ x ∧ σ (AB[i].1) ≠ p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          exact hmem_A ⟨i + 1, by omega⟩
        rw [hσ'_normal _ hne.1 hne.2, hget, ← Function.iterate_succ_apply' (⇑σ)]
        have hmod : (i + 1) % AB.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [List.getElem_append_left hlastA]; simp [A]
      · -- i + 1 = mx - 1, so σ (AB[i].1) = σ^[mx] x = x!
        have hi_eq : i + 1 = mx - 1 := by omega
        have hσeq : σ (AB[i].1) = x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          have : (i + 1).succ = mx := by omega
          rw [this, hper_x]
        rw [hσ'_to_x _ hσeq]
        by_cases hBne : 0 < B.length
        · have hσpx : σ (p x) ≠ p x := (hmem_B ⟨0, by omega⟩).2
          rw [if_pos hσpx]
          have hmod : (i + 1) % AB.length = A.length := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hmod]
          rw [List.getElem_append_right (le_refl _)]; simp [B]
        · -- B is empty, so mpx = 1, σ (p x) = p x, and AB.length = A.length = i + 1
          have hmpx1 : mpx = 1 := by omega
          have hσpx : σ (p x) = p x := by simpa [hmpx1] using hper_px
          rw [if_neg (not_not.mpr hσpx)]
          have hmod : (i + 1) % AB.length = 0 := by
            have : i + 1 = AB.length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          rw [List.getElem_append_left (by omega)]; simp [A]
    · -- i ≥ A.length, in B
      set j := i - A.length
      have hjB : j < B.length := by omega
      have hget : AB[i].1 = σ^[j + 1] (p x) := by
        rw [List.getElem_append_right (by omega)]; simp [B, j]
      by_cases hlastB : j + 1 < B.length
      · have hne : σ (AB[i].1) ≠ x ∧ σ (AB[i].1) ≠ p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          exact hmem_B ⟨j + 1, by omega⟩
        rw [hσ'_normal _ hne.1 hne.2, hget, ← Function.iterate_succ_apply' (⇑σ)]
        have hmod : (i + 1) % AB.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [List.getElem_append_right (by omega)]
        have : i + 1 - A.length = j + 1 := by omega
        simp [B, this]
      · -- j + 1 = mpx - 1, so σ (AB[i].1) = p x!
        have hj_eq : j + 1 = mpx - 1 := by omega
        have hσeq : σ (AB[i].1) = p x := by
          rw [hget, ← Function.iterate_succ_apply' (⇑σ)]
          have : (j + 1).succ = mpx := by omega
          rw [this, hper_px]
        rw [hσ'_to_px _ hσeq]
        have hmod : (i + 1) % AB.length = 0 := by
          have : i + 1 = AB.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        by_cases hAne : 0 < A.length
        · have hσx : σ x ≠ x := (hmem_A ⟨0, by omega⟩).1
          rw [if_pos hσx, List.getElem_append_left hAne]; simp [A]
        · have hmx1 : mx = 1 := by omega
          have hσx : σ x = x := by simpa [hmx1] using hper_x
          rw [if_neg (not_not.mpr hσx), List.getElem_append_right (by omega)]
          simp [B, Nat.zero_sub]
  -- Deduce: AB is nodup and equals the full σ'-orbit of z0 := AB[0]
  let z0 : α' := AB[0]'hAB_pos
  have hAB_iter : ∀ n : ℕ, σ'^[n] z0 = AB[n % AB.length]'(Nat.mod_lt _ hAB_pos) := by
    intro n
    induction n with
    | zero => simp [z0, Nat.zero_mod]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hAB_succ (n % AB.length) (Nat.mod_lt _ hAB_pos)]
      congr 1; simp [Nat.mod_add_mod]
  have hAB_nodup : AB.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Subtype.val hij
      ext
      have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x)
        (by omega : i.1 + 1 < mx) (by omega : j.1 + 1 < mx) hval
      omega
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Subtype.val hij
      ext
      have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := p x)
        (by omega : i.1 + 1 < mpx) (by omega : j.1 + 1 < mpx) hval
      omega
    · intro a ha b hb hab
      subst hab
      rw [List.mem_ofFn] at ha hb
      rcases ha with ⟨i, hi⟩; rcases hb with ⟨j, hj⟩
      have h1 : a.1 ∈ orbitFinset σ x := by rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
      have h2 : a.1 ∈ orbitFinset σ (p x) := by rw [← hj]; exact mem_orbitFinset.mpr ⟨j.1 + 1, rfl⟩
      exact Finset.disjoint_left.mp horb_disj h1 h2
  have hper_z0 : Function.minimalPeriod σ' z0 = AB.length := by
    have hper_ab : Function.IsPeriodicPt (⇑σ') AB.length z0 := by
      show σ'^[AB.length] z0 = z0
      have h1 := hAB_iter AB.length
      simp only [Nat.mod_self] at h1
      exact h1
    have hle : Function.minimalPeriod σ' z0 ≤ AB.length :=
      Function.IsPeriodicPt.minimalPeriod_le hAB_pos hper_ab
    have hpos : 0 < Function.minimalPeriod σ' z0 :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ' z0)
    by_contra hne
    have hlt : Function.minimalPeriod σ' z0 < AB.length := by omega
    have hkeq : σ'^[Function.minimalPeriod σ' z0] z0 = z0 :=
      Function.isPeriodicPt_minimalPeriod (⇑σ') z0
    have h1 := hAB_iter (Function.minimalPeriod σ' z0)
    simp only [Nat.mod_eq_of_lt hlt] at h1
    have h2 : AB[Function.minimalPeriod σ' z0]'hlt = AB[0]'hAB_pos := h1.symm.trans hkeq
    have := (List.Nodup.getElem_inj_iff hAB_nodup).mp h2
    omega
  have hAB_mem_iff : ∀ z : α', z ∈ AB ↔ z.1 ∈ orbitFinset σ x ∨ z.1 ∈ orbitFinset σ (p x) := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hA | hB
      · rcases List.mem_ofFn.mp hA with ⟨i, hi⟩
        left; rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
      · rcases List.mem_ofFn.mp hB with ⟨i, hi⟩
        right; rw [← hi]; exact mem_orbitFinset.mpr ⟨i.1 + 1, rfl⟩
    · rintro (hx_orb | hpx_orb)
      · obtain ⟨n, hn⟩ := mem_orbitFinset.mp hx_orb
        have hrem : σ^[n % mx] x = z.1 := by
          have hdiv : n = n % mx + (n / mx) * mx := by
            have := Nat.div_add_mod n mx; ring_nf at this ⊢; omega
          rw [← hn]
          conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
            Function.IsFixedPt.iterate hper_x]
        have hne0 : n % mx ≠ 0 := by
          intro h0; rw [h0] at hrem; exact z.2.1 hrem.symm
        have hlt : n % mx < mx := Nat.mod_lt n hmx_pos
        apply List.mem_append_left
        rw [List.mem_ofFn]
        refine ⟨⟨n % mx - 1, by omega⟩, Subtype.ext ?_⟩
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n % mx)] using hrem
      · obtain ⟨n, hn⟩ := mem_orbitFinset.mp hpx_orb
        have hrem : σ^[n % mpx] (p x) = z.1 := by
          have hdiv : n = n % mpx + (n / mpx) * mpx := by
            have := Nat.div_add_mod n mpx; ring_nf at this ⊢; omega
          rw [← hn]
          conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
            Function.IsFixedPt.iterate hper_px]
        have hne0 : n % mpx ≠ 0 := by
          intro h0; rw [h0] at hrem; exact z.2.2 hrem.symm
        have hlt : n % mpx < mpx := Nat.mod_lt n hmpx_pos
        apply List.mem_append_right
        rw [List.mem_ofFn]
        refine ⟨⟨n % mpx - 1, by omega⟩, Subtype.ext ?_⟩
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ n % mpx)] using hrem
  have horb_z0 : ∀ z : α', z ∈ orbitFinset σ' z0 ↔ z ∈ AB := by
    intro z
    rw [mem_orbitFinset]
    constructor
    · rintro ⟨n, rfl⟩
      rw [hAB_iter]; exact List.getElem_mem _
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have h1 := hAB_iter i
      simp only [Nat.mod_eq_of_lt hi] at h1
      exact ⟨i, h1⟩
  -- For any z ∉ AB, its σ'-orbit coincides with its σ-orbit!
  have houtside_iter : ∀ (z : α'), z ∉ AB → ∀ n : ℕ, (σ'^[n] z).1 = σ^[n] z.1 := by
    intro z hz n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hne : σ (σ'^[n] z).1 ≠ x ∧ σ (σ'^[n] z).1 ≠ p x := by
        rw [ih, ← Function.iterate_succ_apply' (⇑σ)]
        refine ⟨fun h => hz ((hAB_mem_iff z).mpr (Or.inl (orbitFinset_symm (mem_orbitFinset.mpr ⟨n + 1, h⟩)))),
                fun h => hz ((hAB_mem_iff z).mpr (Or.inr (orbitFinset_symm (mem_orbitFinset.mpr ⟨n + 1, h⟩))))⟩
      rw [hσ'_normal _ hne.1 hne.2, ih]
  -- Count orbits: numCycles σ' + 1 = numCycles σ
  have hnum : numCycles σ' + 1 = numCycles σ := by
    let O := Finset.univ.image (orbitFinset σ)
    let O' := Finset.univ.image (orbitFinset σ')
    let Sx := orbitFinset σ x
    let Spx := orbitFinset σ (p x)
    let Sz0 := orbitFinset σ' z0
    have hSx_ne : Sx ≠ Spx := fun h => hx_not_orb (by rw [show orbitFinset σ x = Spx from h]; exact self_mem_orbitFinset σ (p x))
    have hSx_mem : Sx ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hSpx_mem : Spx ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ (p x))
    have hSz0_mem : Sz0 ∈ O' := Finset.mem_image_of_mem _ (Finset.mem_univ z0)
    -- Map O' \ {Sz0} bijectively to O \ {Sx, Spx} via image Subtype.val!
    have hbij : (O' \ {Sz0}).image (fun T => T.image Subtype.val) = O \ {Sx, Spx} := by
      ext S
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨T, ⟨hTO', hTne⟩, rfl⟩
        rcases Finset.mem_image.mp hTO' with ⟨z, _, rfl⟩
        have hz_not : z ∉ AB := fun h => hTne (orbitFinset_eq_of_mem ((horb_z0 z).mpr h)).symm
        have himg_eq : (orbitFinset σ' z).image Subtype.val = orbitFinset σ z.1 := by
          ext w; simp only [Finset.mem_image, mem_orbitFinset]
          constructor
          · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hz_not n).symm⟩
          · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hz_not n⟩
        rw [himg_eq]
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z.1), ?_, ?_⟩
        · intro heq; exact hz_not ((hAB_mem_iff z).mpr (Or.inl (by dsimp [Sx] at heq; rw [← heq]; exact self_mem_orbitFinset σ z.1)))
        · intro heq; exact hz_not ((hAB_mem_iff z).mpr (Or.inr (by dsimp [Spx] at heq; rw [← heq]; exact self_mem_orbitFinset σ z.1)))
      · rintro ⟨hSO, hne1, hne2⟩
        rcases Finset.mem_image.mp hSO with ⟨w, _, rfl⟩
        have hw_x : w ∉ Sx := fun h => hne1 (orbitFinset_eq_of_mem h).symm
        have hw_px : w ∉ Spx := fun h => hne2 (orbitFinset_eq_of_mem h).symm
        have hw_mem : w ≠ x ∧ w ≠ p x :=
          ⟨fun h => hw_x (h ▸ self_mem_orbitFinset σ x), fun h => hw_px (h ▸ self_mem_orbitFinset σ (p x))⟩
        let z : α' := ⟨w, hw_mem⟩
        have hz_not : z ∉ AB := fun h => by
          rcases (hAB_mem_iff z).mp h with h1 | h2
          · exact hw_x h1
          · exact hw_px h2
        refine ⟨orbitFinset σ' z, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩, ?_⟩
        · intro heq; exact hz_not ((horb_z0 z).mp (by dsimp [Sz0] at heq; rw [← heq]; exact self_mem_orbitFinset σ' z))
        · ext u; simp only [Finset.mem_image, mem_orbitFinset]
          constructor
          · rintro ⟨v, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hz_not n).symm⟩
          · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hz_not n⟩
    have hcard_eq : (O' \ {Sz0}).card = (O \ {Sx, Spx}).card := by
      rw [← hbij, Finset.card_image_of_injective]
      intro T1 T2 h
      ext z
      have h1 := Finset.ext_iff.mp h z.1
      simp only [Finset.mem_image] at h1
      constructor
      · intro hz; obtain ⟨u, hu, heq⟩ := h1.mp ⟨z, hz, rfl⟩; exact (Subtype.ext heq) ▸ hu
      · intro hz; obtain ⟨u, hu, heq⟩ := h1.mpr ⟨z, hz, rfl⟩; exact (Subtype.ext heq) ▸ hu
    have h1 : (O' \ {Sz0}).card + 1 = O'.card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hSz0_mem)
      simpa using this
    have h2 : (O \ {Sx, Spx}).card + 2 = O.card := by
      have hsub : ({Sx, Spx} : Finset _) ⊆ O := by
        intro T hT; rcases Finset.mem_insert.mp hT with rfl | hT2
        · exact hSx_mem
        · rw [Finset.mem_singleton] at hT2; exact hT2 ▸ hSpx_mem
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hSx_ne] at this; exact this
    change O'.card + 1 = O.card
    omega
  -- Construct the MulEquiv : RibbonGroup p σ ≃* RibbonGroup p' σ'
  let prodA' : RibbonGroup p' σ' := (A.map PresentedGroup.of).prod
  let prodB' : RibbonGroup p' σ' := (B.map PresentedGroup.of).prod
  have hAB_rel' : prodA' * prodB' = 1 := by
    have hcw : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' z0) = 1 :=
      PresentedGroup.one_of_mem (Or.inr ⟨z0, rfl⟩)
    have hcw_eq : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' z0) = prodA' * prodB' := by
      dsimp only [cycleWord, prodA', prodB']
      rw [map_list_prod, List.map_ofFn, ← List.prod_append, ← List.map_append]
      congr 1
      apply List.ext_getElem
      · simp [hper_z0, AB]
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_def]
        have hlt : i < AB.length := by simpa [AB] using h2
        have h1' := hAB_iter i
        simp only [Nat.mod_eq_of_lt hlt] at h1'
        rw [h1']; rfl
    rw [← hcw_eq, hcw]
  -- Forward map f : α → RibbonGroup p' σ'
  let f : α → RibbonGroup p' σ' := fun w =>
    if h1 : w = x then prodA'⁻¹
    else if h2 : w = p x then prodA'
    else PresentedGroup.of ⟨w, h1, h2⟩
  have hf_rels : ∀ r ∈ ribbonRels p σ, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [map_mul, show FreeGroup.lift f (FreeGroup.of k) = f k by simp,
          show FreeGroup.lift f (FreeGroup.of (p k)) = f (p k) by simp]
      by_cases hkx : k = x
      · subst hkx; simp [f, hpx_ne.symm]
      · by_cases hkpx : k = p x
        · subst hkpx; simp [f, hp_inv, hpx_ne.symm]
        · have hpkx : p k ≠ x := fun h => hkpx (by rw [← hp_inv k, h])
          have hpkpx : p k ≠ p x := fun h => hkx (by rw [← hp_inv k, h, hp_inv])
          simp only [f, dif_neg hkx, dif_neg hkpx, dif_neg hpkx, dif_neg hpkpx]
          have hpair : PresentedGroup.mk (ribbonRels p' σ')
              (FreeGroup.of ⟨k, hkx, hkpx⟩ * FreeGroup.of (p' ⟨k, hkx, hkpx⟩)) = 1 :=
            PresentedGroup.one_of_mem (Or.inl ⟨⟨k, hkx, hkpx⟩, rfl⟩)
          rw [map_mul] at hpair
          exact hpair
    · by_cases hkx : k ∈ orbitFinset σ x
      · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp hkx
        apply cycleWord_map_iterate_eq_one
        unfold cycleWord
        rw [map_list_prod, List.map_ofFn]
        have hsplit : (List.ofFn ((FreeGroup.lift f ∘ fun i : Fin mx => FreeGroup.of (σ^[i.1] x)))) =
            f x :: A.map PresentedGroup.of := by
          apply List.ext_getElem
          · simp [A]; omega
          · intro i h1 h2
            cases i with
            | zero =>
              simp only [List.getElem_ofFn, List.getElem_cons_zero, Function.comp_def,
                Function.iterate_zero_apply]
              exact show FreeGroup.lift f (FreeGroup.of x) = f x by simp
            | succ i =>
              simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map, Function.comp_def]
              rw [show FreeGroup.lift f (FreeGroup.of (σ^[i + 1] x)) = f (σ^[i + 1] x) by simp]
              have hi_lt : i < mx - 1 := by simp [A] at h2; omega
              have hne := hmem_A ⟨i, hi_lt⟩
              simp only [f, dif_neg hne.1, dif_neg hne.2, A, List.getElem_ofFn]
        rw [hsplit, List.prod_cons]
        simp [f, prodA']
      · by_cases hkpx : k ∈ orbitFinset σ (p x)
        · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp hkpx
          apply cycleWord_map_iterate_eq_one
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn]
          have hsplit : (List.ofFn ((FreeGroup.lift f ∘ fun i : Fin mpx => FreeGroup.of (σ^[i.1] (p x))))) =
              f (p x) :: B.map PresentedGroup.of := by
            apply List.ext_getElem
            · simp [B]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_ofFn, List.getElem_cons_zero, Function.comp_def,
                  Function.iterate_zero_apply]
                exact show FreeGroup.lift f (FreeGroup.of (p x)) = f (p x) by simp
              | succ i =>
                simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map, Function.comp_def]
                rw [show FreeGroup.lift f (FreeGroup.of (σ^[i + 1] (p x))) = f (σ^[i + 1] (p x)) by simp]
                have hi_lt : i < mpx - 1 := by simp [B] at h2; omega
                have hne := hmem_B ⟨i, hi_lt⟩
                simp only [f, dif_neg hne.1, dif_neg hne.2, B, List.getElem_ofFn]
          rw [hsplit, List.prod_cons]
          simp only [f, dif_neg hpx_ne.symm, dif_pos rfl]
          exact hAB_rel'
        · have hk_mem : k ≠ x ∧ k ≠ p x :=
            ⟨fun h => hkx (h ▸ self_mem_orbitFinset σ x), fun h => hkpx (h ▸ self_mem_orbitFinset σ (p x))⟩
          let kz : α' := ⟨k, hk_mem⟩
          have hkz_not : kz ∉ AB := fun h => by
            rcases (hAB_mem_iff kz).mp h with h1 | h2
            · exact hkx h1
            · exact hkpx h2
          have hper_eq : Function.minimalPeriod σ' kz = Function.minimalPeriod σ k := by
            rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset]
            have himg : (orbitFinset σ' kz).image Subtype.val = orbitFinset σ k := by
              ext w; simp only [Finset.mem_image, mem_orbitFinset]
              constructor
              · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter kz hkz_not n).symm⟩
              · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] kz, ⟨n, rfl⟩, houtside_iter kz hkz_not n⟩
            rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
          have hcw' : PresentedGroup.mk (ribbonRels p' σ') (cycleWord σ' kz) = 1 :=
            PresentedGroup.one_of_mem (Or.inr ⟨kz, rfl⟩)
          rw [← hcw']
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
          congr 1
          apply List.ext_getElem
          · simp [hper_eq]
          · intro i h1 h2
            simp only [List.getElem_ofFn, Function.comp_def]
            rw [show FreeGroup.lift f (FreeGroup.of (σ^[i] k)) = f (σ^[i] k) by simp]
            have hi_eq := houtside_iter kz hkz_not i
            rw [← hi_eq]
            simp only [f, dif_neg (σ'^[i] kz).2.1, dif_neg (σ'^[i] kz).2.2]
            rfl
  -- Backward map g : α' → RibbonGroup p σ
  let g : α' → RibbonGroup p σ := fun z => PresentedGroup.of z.1
  have hg_rels : ∀ r ∈ ribbonRels p' σ', FreeGroup.lift g r = 1 := by
    intro r hr
    rcases hr with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [map_mul, show FreeGroup.lift g (FreeGroup.of z) = g z by simp,
          show FreeGroup.lift g (FreeGroup.of (p' z)) = g (p' z) by simp]
      have hpair : PresentedGroup.mk (ribbonRels p σ) (FreeGroup.of z.1 * FreeGroup.of (p z.1)) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨z.1, rfl⟩)
      rw [map_mul] at hpair
      exact hpair
    · by_cases hzAB : z ∈ AB
      · obtain ⟨n, rfl⟩ := mem_orbitFinset.mp ((horb_z0 z).mpr hzAB)
        apply cycleWord_map_iterate_eq_one
        have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
        have hcw_px : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ (p x)) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨p x, rfl⟩)
        have hpair_x : (PresentedGroup.of x : RibbonGroup p σ) * PresentedGroup.of (p x) = 1 := by
          have hp := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨x, rfl⟩)
          rw [map_mul] at hp; exact hp
        have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
          rw [← hcw_x]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
              PresentedGroup.of x :: A.map g := by
            apply List.ext_getElem
            · simp [A]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                rfl
          rw [hlist, List.prod_cons]
        have hsplitB : (PresentedGroup.of (p x) : RibbonGroup p σ) * (B.map g).prod = 1 := by
          rw [← hcw_px]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mpx => FreeGroup.of (σ^[i.1] (p x))) =
              PresentedGroup.of (p x) :: B.map g := by
            apply List.ext_getElem
            · simp [B]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, B, g]
                rfl
          rw [hlist, List.prod_cons]
        have hval : FreeGroup.lift g (cycleWord σ' z0) = (A.map g).prod * (B.map g).prod := by
          unfold cycleWord
          rw [map_list_prod, List.map_ofFn, ← List.prod_append, ← List.map_append]
          congr 1
          apply List.ext_getElem
          · simp [hper_z0, AB]
          · intro i h1 h2
            simp only [List.getElem_ofFn, List.getElem_map, Function.comp_def]
            have hlt : i < AB.length := by simpa [AB] using h2
            have h1' := hAB_iter i
            simp only [Nat.mod_eq_of_lt hlt] at h1'
            rw [show FreeGroup.lift g (FreeGroup.of (σ'^[i] z0)) = g (σ'^[i] z0) by simp, h1']
        rw [hval]
        have hA_eq : (A.map g).prod = (PresentedGroup.of x : RibbonGroup p σ)⁻¹ :=
          eq_inv_of_mul_eq_one_right hsplitA
        have hB_eq : (B.map g).prod = (PresentedGroup.of (p x) : RibbonGroup p σ)⁻¹ :=
          eq_inv_of_mul_eq_one_right hsplitB
        have hpx_eq : (PresentedGroup.of (p x) : RibbonGroup p σ) = (PresentedGroup.of x)⁻¹ :=
          eq_inv_of_mul_eq_one_right hpair_x
        rw [hA_eq, hB_eq, hpx_eq, inv_inv, inv_mul_cancel]
      · have hper_eq : Function.minimalPeriod σ' z = Function.minimalPeriod σ z.1 := by
          rw [minimalPeriod_eq_card_orbitFinset, minimalPeriod_eq_card_orbitFinset]
          have himg : (orbitFinset σ' z).image Subtype.val = orbitFinset σ z.1 := by
            ext w; simp only [Finset.mem_image, mem_orbitFinset]
            constructor
            · rintro ⟨u, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (houtside_iter z hzAB n).symm⟩
            · rintro ⟨n, rfl⟩; exact ⟨σ'^[n] z, ⟨n, rfl⟩, houtside_iter z hzAB n⟩
          rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
        have hcw : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ z.1) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨z.1, rfl⟩)
        rw [← hcw]
        unfold cycleWord
        rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [hper_eq]
        · intro i h1 h2
          simp only [List.getElem_ofFn, Function.comp_def]
          rw [show FreeGroup.lift g (FreeGroup.of (σ'^[i] z)) = PresentedGroup.of (σ'^[i] z).1 by simp [g],
              houtside_iter z hzAB i]
          rfl
  let φ : RibbonGroup p σ →* RibbonGroup p' σ' := PresentedGroup.toGroup hf_rels
  let ψ : RibbonGroup p' σ' →* RibbonGroup p σ := PresentedGroup.toGroup hg_rels
  have hψφ : ∀ u : RibbonGroup p σ, ψ (φ u) = u := by
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro w
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, PresentedGroup.toGroup.of]
      by_cases hwx : w = x
      · rw [hwx]
        simp only [f, dif_pos rfl, map_inv, prodA', map_list_prod, List.map_map]
        have hmap : (A.map (ψ ∘ PresentedGroup.of)) = A.map g := by
          apply List.map_congr_left
          intro a _; exact PresentedGroup.toGroup.of hg_rels
        rw [hmap]
        have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
          PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
        have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
          rw [← hcw_x]
          unfold cycleWord
          rw [map_list_prod]
          have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
              (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
              PresentedGroup.of x :: A.map g := by
            apply List.ext_getElem
            · simp [A]; omega
            · intro i h1 h2
              cases i with
              | zero =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                  Function.iterate_zero_apply]
                rfl
              | succ i =>
                simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                rfl
          rw [hlist, List.prod_cons]
        exact inv_eq_of_mul_eq_one_left hsplitA
      · by_cases hwpx : w = p x
        · rw [hwpx]
          simp only [f, dif_neg hpx_ne.symm, dif_pos rfl]
          change ψ ((A.map PresentedGroup.of).prod) = _
          rw [map_list_prod, List.map_map]
          have hmap : (A.map (ψ ∘ PresentedGroup.of)) = A.map g := by
            apply List.map_congr_left
            intro a _; exact PresentedGroup.toGroup.of hg_rels
          rw [hmap]
          have hcw_x : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x) = 1 :=
            PresentedGroup.one_of_mem (Or.inr ⟨x, rfl⟩)
          have hpair_x : (PresentedGroup.of x : RibbonGroup p σ) * PresentedGroup.of (p x) = 1 := by
            have hp := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨x, rfl⟩)
            rw [map_mul] at hp; exact hp
          have hsplitA : (PresentedGroup.of x : RibbonGroup p σ) * (A.map g).prod = 1 := by
            rw [← hcw_x]
            unfold cycleWord
            rw [map_list_prod]
            have hlist : List.map (PresentedGroup.mk (ribbonRels p σ))
                (List.ofFn fun i : Fin mx => FreeGroup.of (σ^[i.1] x)) =
                PresentedGroup.of x :: A.map g := by
              apply List.ext_getElem
              · simp [A]; omega
              · intro i h1 h2
                cases i with
                | zero =>
                  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_zero,
                    Function.iterate_zero_apply]
                  rfl
                | succ i =>
                  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, A, g]
                  rfl
            rw [hlist, List.prod_cons]
          exact mul_left_cancel (hsplitA.trans hpair_x.symm)
        · simp only [f, dif_neg hwx, dif_neg hwpx]
          exact PresentedGroup.toGroup.of hg_rels
    exact fun u => DFunLike.congr_fun hcomp u
  have hφψ : ∀ u : RibbonGroup p' σ', φ (ψ u) = u := by
    have hcomp : φ.comp ψ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro z
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, PresentedGroup.toGroup.of, g,
        φ, PresentedGroup.toGroup.of, f, dif_neg z.2.1, dif_neg z.2.2]
      rfl
    exact fun u => DFunLike.congr_fun hcomp u
  exact ⟨α', inferInstance, inferInstance, p', σ', hcard', hnum, hp'_inv, hp'_fix, hc'_single,
    ⟨{ toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ, map_mul' := fun a b => φ.map_mul a b }⟩⟩

end RibbonMergeStep


section Brahana
abbrev surfaceRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g =>
    let a := FreeGroup.of (i, false)
    let b := FreeGroup.of (i, true)
    a * b * a⁻¹ * b⁻¹).prod

def evalLit {ι : Type*} (x : ι × Bool) : FreeGroup ι :=
  if x.2 then (FreeGroup.of x.1)⁻¹ else FreeGroup.of x.1

def evalWord {ι : Type*} (W : List (ι × Bool)) : FreeGroup ι :=
  (W.map evalLit).prod

def flipLit {ι : Type*} : Equiv.Perm (ι × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl

lemma evalWord_append {ι : Type*} (L₁ L₂ : List (ι × Bool)) :
    evalWord (L₁ ++ L₂) = evalWord L₁ * evalWord L₂ := by
  simp [evalWord]

lemma list_take_one_drop {β : Type*} (L : List β) (k : ℕ) (hk : k < L.length) :
    (L.drop k).take 1 = [L[k]'hk] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi0 : i = 0 := by simp at h2; omega
    subst hi0
    simp

/-- Cyclic successor in a nodup exhaustive list `W` on a finite type `β`. -/
def listNext {β : Type*} [DecidableEq β] (W : List β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W) :
    Equiv.Perm β :=
  if h0 : W.length = 0 then Equiv.refl β
  else
  have hpos : 0 < W.length := Nat.pos_of_ne_zero h0
  { toFun := fun x => W[(W.idxOf x + 1) % W.length]'(Nat.mod_lt _ hpos)
    invFun := fun x => W[(W.idxOf x + (W.length - 1)) % W.length]'(Nat.mod_lt _ hpos)
    left_inv := fun x => by
      dsimp only
      have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
      have hidx : (W.idxOf (W[(W.idxOf x + 1) % W.length]'(Nat.mod_lt _ hpos)) + (W.length - 1)) % W.length = W.idxOf x := by
        rw [List.Nodup.idxOf_getElem hnd, Nat.mod_add_mod]
        have : W.idxOf x + 1 + (W.length - 1) = W.idxOf x + W.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      simp only [hidx, List.getElem_idxOf]
    right_inv := fun x => by
      dsimp only
      have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
      have hidx : (W.idxOf (W[(W.idxOf x + (W.length - 1)) % W.length]'(Nat.mod_lt _ hpos)) + 1) % W.length = W.idxOf x := by
        rw [List.Nodup.idxOf_getElem hnd, Nat.mod_add_mod]
        have : W.idxOf x + (W.length - 1) + 1 = W.idxOf x + W.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      simp only [hidx, List.getElem_idxOf] }

def wordCorner {ι : Type*} [DecidableEq ι] (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W) : Equiv.Perm (ι × Bool) :=
  flipLit.trans (listNext W hnd hmem)

lemma listNext_getElem {β : Type*} [DecidableEq β] (W : List β) (hnd : W.Nodup)
    (hmem : ∀ x, x ∈ W) (i : ℕ) (hi : i < W.length) :
    listNext W hnd hmem (W[i]'hi) = W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
  have hne : W.length ≠ 0 := by omega
  unfold listNext
  rw [dif_neg hne]
  dsimp only
  simp [List.Nodup.idxOf_getElem hnd]

lemma listNext_rotate {β : Type*} [DecidableEq β] (L₁ L₂ : List β)
    (hnd : (L₁ ++ L₂).Nodup) (hmem : ∀ x, x ∈ L₁ ++ L₂)
    (hnd' : (L₂ ++ L₁).Nodup) (hmem' : ∀ x, x ∈ L₂ ++ L₁) :
    listNext (L₂ ++ L₁) hnd' hmem' = listNext (L₁ ++ L₂) hnd hmem := by
  ext x
  by_cases h0 : (L₁ ++ L₂).length = 0
  · have h0' : (L₂ ++ L₁).length = 0 := by simp at h0 ⊢; exact ⟨h0.2, h0.1⟩
    simp [listNext, h0, h0']
  · have hpos : 0 < (L₁ ++ L₂).length := Nat.pos_of_ne_zero h0
    have hlen12 : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    have hlen21 : (L₂ ++ L₁).length = L₂.length + L₁.length := List.length_append
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem x)
    rw [listNext_getElem (L₁ ++ L₂) hnd hmem i hi]
    by_cases hi1 : i < L₁.length
    · have hi2 : L₂.length + i < (L₂ ++ L₁).length := by omega
      have heq : (L₁ ++ L₂)[i]'hi = (L₂ ++ L₁)[L₂.length + i]'hi2 := by
        rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
        congr 1; omega
      rw [heq, listNext_getElem (L₂ ++ L₁) hnd' hmem' (L₂.length + i) hi2]
      by_cases hi1' : i + 1 < L₁.length
      · have hmod1 : (L₂.length + i + 1) % (L₂ ++ L₁).length = L₂.length + (i + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1, hmod2]
        rw [List.getElem_append_right (by omega), List.getElem_append_left hi1']
        congr 1; omega
      · have hieq : i + 1 = L₁.length := by omega
        have hmod1 : (L₂.length + i + 1) % (L₂ ++ L₁).length = 0 := by
          have : L₂.length + i + 1 = (L₂ ++ L₁).length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod1]
        by_cases hL2 : 0 < L₂.length
        · have hmod2 : (i + 1) % (L₁ ++ L₂).length = L₁.length := by
            rw [hieq]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod2]
          rw [List.getElem_append_left hL2, List.getElem_append_right (le_refl _)]
          simp
        · have hL20 : L₂.length = 0 := by omega
          have hmod2 : (i + 1) % (L₁ ++ L₂).length = 0 := by
            have : i + 1 = (L₁ ++ L₂).length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod2]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp [hL20]
    · set j := i - L₁.length
      have hj : j < L₂.length := by omega
      have hj2 : j < (L₂ ++ L₁).length := by omega
      have heq : (L₁ ++ L₂)[i]'hi = (L₂ ++ L₁)[j]'hj2 := by
        rw [List.getElem_append_right (by omega), List.getElem_append_left hj]
      rw [heq, listNext_getElem (L₂ ++ L₁) hnd' hmem' j hj2]
      by_cases hj' : j + 1 < L₂.length
      · have hmod1 : (j + 1) % (L₂ ++ L₁).length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod1, hmod2]
        rw [List.getElem_append_left hj', List.getElem_append_right (by omega)]
        congr 1; omega
      · have hjeq : j + 1 = L₂.length := by omega
        have hmod2 : (i + 1) % (L₁ ++ L₂).length = 0 := by
          have : i + 1 = (L₁ ++ L₂).length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod2]
        by_cases hL1 : 0 < L₁.length
        · have hmod1 : (j + 1) % (L₂ ++ L₁).length = L₂.length := by
            rw [hjeq]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod1]
          rw [List.getElem_append_right (le_refl _), List.getElem_append_left hL1]
          simp
        · have hL10 : L₁.length = 0 := by omega
          have hmod1 : (j + 1) % (L₂ ++ L₁).length = 0 := by
            have : j + 1 = (L₂ ++ L₁).length := by omega
            rw [this, Nat.mod_self]
          simp only [hmod1]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hL10]

lemma exists_linked_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h2 : 2 ≤ Fintype.card ι) (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hnopin : ∀ x : ι × Bool, listNext W hnd hmem x ≠ flipLit x) :
    ∃ (a b : ι) (sa sb : Bool) (U V X Y : List (ι × Bool)) (P Q : List (ι × Bool)),
      a ≠ b ∧ W = P ++ Q ∧
      Q ++ P = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y := by
  have hlen : W.length = 2 * Fintype.card ι := by
    have h1 : W.toFinset.card = W.length := List.toFinset_card_of_nodup hnd
    have h2' : W.toFinset = Finset.univ := by ext x; simp [hmem x]
    rw [← h1, h2', Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hpos : 0 < W.length := by omega
  let cdist : ι × Bool → ℕ := fun x =>
    (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length
  have hcdist_ge2 : ∀ x : ι × Bool, 2 ≤ cdist x := by
    intro x
    have hx : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem x)
    have hfx : W.idxOf (flipLit x) < W.length := List.idxOf_lt_length_iff.mpr (hmem (flipLit x))
    have hne : W.idxOf (flipLit x) ≠ W.idxOf x := by
      intro heq
      have h1 : flipLit x = x := by
        have hg1 : W[W.idxOf (flipLit x)]'hfx = flipLit x := List.getElem_idxOf hfx
        have hg2 : W[W.idxOf x]'hx = x := List.getElem_idxOf hx
        calc flipLit x = W[W.idxOf (flipLit x)]'hfx := hg1.symm
          _ = W[W.idxOf x]'hx := by congr 1
          _ = x := hg2
      rcases x with ⟨i, b⟩; cases b <;> simp [flipLit] at h1
    have hne0 : cdist x ≠ 0 := by
      intro h0
      dsimp [cdist] at h0
      by_cases hlt : W.idxOf x ≤ W.idxOf (flipLit x)
      · have : (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length = W.idxOf (flipLit x) - W.idxOf x := by
          have hsub : W.idxOf (flipLit x) + W.length - W.idxOf x = (W.idxOf (flipLit x) - W.idxOf x) + W.length := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    have hne1 : cdist x ≠ 1 := by
      intro h1
      dsimp [cdist] at h1
      have hnext : (W.idxOf x + 1) % W.length = W.idxOf (flipLit x) := by
        by_cases hlt : W.idxOf x ≤ W.idxOf (flipLit x)
        · have : (W.idxOf (flipLit x) + W.length - W.idxOf x) % W.length = W.idxOf (flipLit x) - W.idxOf x := by
            have hsub : W.idxOf (flipLit x) + W.length - W.idxOf x = (W.idxOf (flipLit x) - W.idxOf x) + W.length := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : W.idxOf x + 1 = W.length ∧ W.idxOf (flipLit x) = 0 := by omega
          rw [this.1, this.2, Nat.mod_self]
      have hbad : listNext W hnd hmem x = flipLit x := by
        have hget : W[W.idxOf x]'hx = x := List.getElem_idxOf hx
        conv_lhs => rw [← hget]
        rw [listNext_getElem W hnd hmem (W.idxOf x) hx]
        simp only [hnext, List.getElem_idxOf]
      exact hnopin x hbad
    omega
  have hne_univ : (Finset.univ : Finset (ι × Bool)).Nonempty := by
    have : 0 < Fintype.card (ι × Bool) := by simp; omega
    exact Fintype.card_pos_iff.mp this |> fun ⟨e⟩ => ⟨e, Finset.mem_univ e⟩
  obtain ⟨x0, _, hx0_min⟩ := Finset.exists_min_image Finset.univ cdist hne_univ
  set k := W.idxOf x0
  have hk : k < W.length := List.idxOf_lt_length_iff.mpr (hmem x0)
  let P := W.take k
  let Q := W.drop k
  have hPQ : W = P ++ Q := (List.take_append_drop k W).symm
  let W1 := Q ++ P
  have hW1_len : W1.length = W.length := by simp [W1, P, Q]; omega
  have hW1_nd : W1.Nodup := by
    have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
    exact (hperm.nodup_iff).mp hnd
  have hW1_mem : ∀ x, x ∈ W1 := fun x => by
    have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
    exact hperm.subset (hmem x)
  have hW1_zero : W1[0]'(by omega) = x0 := by
    have hQpos : 0 < Q.length := by simp [Q]; omega
    rw [List.getElem_append_left hQpos]
    simp [Q, k]
  have hW1_idx : ∀ y : ι × Bool, W1.idxOf y = (W.idxOf y + W.length - k) % W.length := by
    intro y
    have hy : W.idxOf y < W.length := List.idxOf_lt_length_iff.mpr (hmem y)
    have hpos_lt : (W.idxOf y + W.length - k) % W.length < W1.length := by rw [hW1_len]; exact Nat.mod_lt _ hpos
    have hget : W1[(W.idxOf y + W.length - k) % W.length]'hpos_lt = y := by
      by_cases hle : k ≤ W.idxOf y
      · have hmod : (W.idxOf y + W.length - k) % W.length = W.idxOf y - k := by
          have : W.idxOf y + W.length - k = (W.idxOf y - k) + W.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
        have hltQ : W.idxOf y - k < Q.length := by simp [Q]; omega
        rw [List.getElem_append_left hltQ]
        simp [Q, Nat.add_sub_cancel' hle]
      · have hmod : (W.idxOf y + W.length - k) % W.length = W.idxOf y + W.length - k :=
          Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hgeQ : Q.length ≤ W.idxOf y + W.length - k := by simp [Q]; omega
        rw [List.getElem_append_right hgeQ]
        simp only [Q, List.length_drop, P, List.getElem_take]
        have : W.idxOf y + W.length - k - (W.length - k) = W.idxOf y := by omega
        simp [this]
    have h1 := List.Nodup.idxOf_getElem hW1_nd ((W.idxOf y + W.length - k) % W.length) hpos_lt
    rwa [hget] at h1
  set d := cdist x0
  have hd_ge2 : 2 ≤ d := hcdist_ge2 x0
  have hd_lt : d < W1.length := by rw [hW1_len]; exact Nat.mod_lt _ hpos
  have hW1_d : W1[d]'hd_lt = flipLit x0 := by
    have hidx : W1.idxOf (flipLit x0) = d := hW1_idx (flipLit x0)
    have hlt' : W1.idxOf (flipLit x0) < W1.length := by rw [hidx]; exact hd_lt
    have hg : W1[W1.idxOf (flipLit x0)]'hlt' = flipLit x0 := List.getElem_idxOf hlt'
    calc W1[d]'hd_lt = W1[W1.idxOf (flipLit x0)]'hlt' := by congr 1; exact hidx.symm
      _ = flipLit x0 := hg
  let y0 := W1[1]'(by omega)
  have hy0_ne_a : y0.1 ≠ x0.1 := by
    intro heq
    have : y0 = x0 ∨ y0 = flipLit x0 := by
      cases hy : y0.2 <;> cases hx : x0.2 <;> simp [flipLit, Prod.ext_iff, heq, hy, hx]
    rcases this with h1 | h2
    · have := (List.Nodup.getElem_inj_iff hW1_nd).mp (h1.trans hW1_zero.symm); omega
    · have := (List.Nodup.getElem_inj_iff hW1_nd).mp (h2.trans hW1_d.symm); omega
  have hfy0_gt_d : d < W1.idxOf (flipLit y0) := by
    have hy0_idx : W1.idxOf y0 = 1 := List.Nodup.idxOf_getElem hW1_nd 1 (by omega)
    have hfy0_lt : W1.idxOf (flipLit y0) < W1.length := List.idxOf_lt_length_iff.mpr (hW1_mem _)
    have hfy0_ne0 : W1.idxOf (flipLit y0) ≠ 0 := by
      intro h0
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = x0 := by rw [← hg, ← hW1_zero]; congr 1
      exact hy0_ne_a (by simpa [flipLit] using congrArg Prod.fst heq)
    have hfy0_ne1 : W1.idxOf (flipLit y0) ≠ 1 := by
      intro h1
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = y0 := by
        rw [← hg]; change W1[W1.idxOf (flipLit y0)]'hfy0_lt = W1[1]'(by omega); congr 1
      rcases y0 with ⟨yi, yb⟩; cases yb <;> simp [flipLit] at heq
    have hfy0_ned : W1.idxOf (flipLit y0) ≠ d := by
      intro hd'
      have hg := List.getElem_idxOf hfy0_lt
      have heq : flipLit y0 = flipLit x0 := by rw [← hg, ← hW1_d]; congr 1
      exact hy0_ne_a (by simpa [flipLit] using congrArg Prod.fst heq)
    by_contra hle
    have hlt_d : W1.idxOf (flipLit y0) < d := by omega
    have hcdist_y0 : cdist y0 = W1.idxOf (flipLit y0) - 1 := by
      have h1 := hW1_idx y0
      have h2 := hW1_idx (flipLit y0)
      rw [hy0_idx] at h1
      have hmod_eq : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) % W.length =
          (W1.idxOf (flipLit y0) + W.length - 1) % W.length := by
        have hiy := List.idxOf_lt_length_iff.mpr (hmem y0)
        have hify := List.idxOf_lt_length_iff.mpr (hmem (flipLit y0))
        have hcongr1 : W.idxOf y0 + W.length - k ≡ 1 [MOD W.length] := by
          rw [Nat.ModEq, ← h1, Nat.mod_eq_of_lt (by omega)]
        have hcongr2 : W.idxOf (flipLit y0) + W.length - k ≡ W1.idxOf (flipLit y0) [MOD W.length] := by
          rw [Nat.ModEq, ← h2, Nat.mod_eq_of_lt (by omega)]
        change (W.idxOf (flipLit y0) + W.length - W.idxOf y0) ≡ (W1.idxOf (flipLit y0) + W.length - 1) [MOD W.length]
        have hadd1 : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + (W.idxOf y0 + W.length - k) =
            (W.idxOf (flipLit y0) + W.length - k) + W.length := by omega
        have hadd2 : (W1.idxOf (flipLit y0) + W.length - 1) + 1 =
            W1.idxOf (flipLit y0) + W.length := by omega
        have hmodL : (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + 1 ≡
            W1.idxOf (flipLit y0) + W.length [MOD W.length] := by
          calc (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + 1
              ≡ (W.idxOf (flipLit y0) + W.length - W.idxOf y0) + (W.idxOf y0 + W.length - k) [MOD W.length] :=
                Nat.ModEq.add_left _ hcongr1.symm
            _ = (W.idxOf (flipLit y0) + W.length - k) + W.length := hadd1
            _ ≡ W1.idxOf (flipLit y0) + W.length [MOD W.length] := Nat.ModEq.add_right _ hcongr2
        rw [← hadd2] at hmodL
        exact Nat.ModEq.add_right_cancel' 1 hmodL
      dsimp [cdist]
      rw [hmod_eq]
      have hsub : W1.idxOf (flipLit y0) + W.length - 1 = (W1.idxOf (flipLit y0) - 1) + W.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmin := hx0_min y0 (Finset.mem_univ y0)
    omega
  set e := W1.idxOf (flipLit y0)
  have he_lt : e < W1.length := List.idxOf_lt_length_iff.mpr (hW1_mem _)
  have hW1_e : W1[e]'he_lt = flipLit y0 := List.getElem_idxOf he_lt
  let U : List (ι × Bool) := []
  let V : List (ι × Bool) := (W1.drop 2).take (d - 2)
  let X : List (ι × Bool) := (W1.drop (d + 1)).take (e - (d + 1))
  let Y : List (ι × Bool) := W1.drop (e + 1)
  refine ⟨x0.1, y0.1, x0.2, y0.2, U, V, X, Y, P, Q, hy0_ne_a.symm, hPQ, ?_⟩
  have h1 : W1 = W1.take 1 ++ W1.drop 1 := (List.take_append_drop 1 W1).symm
  have htake1 : W1.take 1 = [(x0.1, x0.2)] := by
    have := list_take_one_drop W1 0 (by omega); simp [hW1_zero] at this; exact this
  have h2 : W1.drop 1 = (W1.drop 1).take 1 ++ W1.drop 2 := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop 1), List.drop_drop]
  have htake2 : (W1.drop 1).take 1 = [(y0.1, y0.2)] := by
    have := list_take_one_drop W1 1 (by omega); simpa [y0] using this
  have h3 : W1.drop 2 = V ++ W1.drop d := by
    have := (List.take_append_drop (d - 2) (W1.drop 2)).symm
    rw [List.drop_drop, show 2 + (d - 2) = d by omega] at this
    exact this
  have h4 : W1.drop d = (W1.drop d).take 1 ++ W1.drop (d + 1) := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop d), List.drop_drop]
  have htake_d : (W1.drop d).take 1 = [(x0.1, !x0.2)] := by
    have := list_take_one_drop W1 d hd_lt; rw [hW1_d] at this; exact this
  have h5 : W1.drop (d + 1) = X ++ W1.drop e := by
    have := (List.take_append_drop (e - (d + 1)) (W1.drop (d + 1))).symm
    rw [List.drop_drop, show (d + 1) + (e - (d + 1)) = e by omega] at this
    exact this
  have h6 : W1.drop e = (W1.drop e).take 1 ++ Y := by
    conv_lhs => rw [← List.take_append_drop 1 (W1.drop e), List.drop_drop]
  have htake_e : (W1.drop e).take 1 = [(y0.1, !y0.2)] := by
    have := list_take_one_drop W1 e he_lt; rw [hW1_e] at this; exact this
  change W1 = _
  rw [h1, htake1, h2, htake2, h3, h4, htake_d, h5, h6, htake_e]
  simp [U, List.append_assoc]

def handleAutom {ι : Type*} [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (u v x : FreeGroup ι)
    (hu : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ u = u)
    (hv : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ v = v)
    (hx : ∀ φ : FreeGroup ι →* FreeGroup ι, (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) → φ x = x) :
    FreeGroup ι ≃* FreeGroup ι := by
  let fwd : FreeGroup ι →* FreeGroup ι := FreeGroup.lift fun c =>
    if c = a then (x * v * u) * FreeGroup.of a * u⁻¹
    else if c = b then FreeGroup.of b * (v * u)⁻¹
    else FreeGroup.of c
  let bwd : FreeGroup ι →* FreeGroup ι := FreeGroup.lift fun c =>
    if c = a then (x * v * u)⁻¹ * FreeGroup.of a * u
    else if c = b then FreeGroup.of b * (v * u)
    else FreeGroup.of c
  have hfwd_fix : ∀ c, c ≠ a → c ≠ b → fwd (FreeGroup.of c) = FreeGroup.of c := by
    intro c hca hcb; simp [fwd, hca, hcb]
  have hbwd_fix : ∀ c, c ≠ a → c ≠ b → bwd (FreeGroup.of c) = FreeGroup.of c := by
    intro c hca hcb; simp [bwd, hca, hcb]
  have h1 : bwd.comp fwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have hfc : fwd (FreeGroup.of c) =
        if c = a then (x * v * u) * FreeGroup.of a * u⁻¹
        else if c = b then FreeGroup.of b * (v * u)⁻¹
        else FreeGroup.of c := by simp [fwd]
    rw [hfc]
    by_cases hca : c = a
    · subst hca
      simp only [ite_true, map_mul, map_inv, hu bwd hbwd_fix, hv bwd hbwd_fix, hx bwd hbwd_fix]
      have hba : bwd (FreeGroup.of c) = (x * v * u)⁻¹ * FreeGroup.of c * u := by simp [bwd]
      rw [hba]; group
    · by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hca, ite_true, map_mul, map_inv, hu bwd hbwd_fix, hv bwd hbwd_fix]
        have hbb : bwd (FreeGroup.of c) = FreeGroup.of c * (v * u) := by simp [bwd, hca]
        rw [hbb]; group
      · simp [hca, hcb, bwd]
  have h2 : fwd.comp bwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro c
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    have hbc : bwd (FreeGroup.of c) =
        if c = a then (x * v * u)⁻¹ * FreeGroup.of a * u
        else if c = b then FreeGroup.of b * (v * u)
        else FreeGroup.of c := by simp [bwd]
    rw [hbc]
    by_cases hca : c = a
    · subst hca
      simp only [ite_true, map_mul, map_inv, hu fwd hfwd_fix, hv fwd hfwd_fix, hx fwd hfwd_fix]
      have hfa : fwd (FreeGroup.of c) = (x * v * u) * FreeGroup.of c * u⁻¹ := by simp [fwd]
      rw [hfa]; group
    · by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hca, ite_true, map_mul, map_inv, hu fwd hfwd_fix, hv fwd hfwd_fix]
        have hfb : fwd (FreeGroup.of c) = FreeGroup.of c * (v * u)⁻¹ := by simp [fwd, hca]
        rw [hfb]; group
      · simp [hca, hcb, fwd]
  exact
  { toFun := fwd, invFun := bwd,
    left_inv := fun w => DFunLike.congr_fun h1 w,
    right_inv := fun w => DFunLike.congr_fun h2 w,
    map_mul' := fun w1 w2 => fwd.map_mul w1 w2 }

lemma listNext_succ_of_append {β : Type*} [DecidableEq β]
    (W P Q : List β) (u v : β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hW : W = P ++ [u, v] ++ Q) : listNext W hnd hmem u = v := by
  subst hW
  have hi : P.length < (P ++ [u, v] ++ Q).length := by simp
  have hi1 : P.length + 1 < (P ++ [u, v] ++ Q).length := by simp
  have hgetu : (P ++ [u, v] ++ Q)[P.length]'hi = u := by
    simp [List.append_assoc]
  have hgetv : (P ++ [u, v] ++ Q)[P.length + 1]'hi1 = v := by
    simp [List.append_assoc]
  have hstep := listNext_getElem (P ++ [u, v] ++ Q) hnd hmem P.length hi
  rw [hgetu] at hstep
  have hmod : (P.length + 1) % (P ++ [u, v] ++ Q).length = P.length + 1 := Nat.mod_eq_of_lt hi1
  simp only [hmod, hgetv] at hstep
  exact hstep

lemma listNext_last_of_cons {β : Type*} [DecidableEq β]
    (W M : List β) (v u : β) (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hW : W = [v] ++ M ++ [u]) : listNext W hnd hmem u = v := by
  subst hW
  have hi : 1 + M.length < ([v] ++ M ++ [u]).length := by simp; omega
  have hgetu : ([v] ++ M ++ [u])[1 + M.length]'hi = u := by
    rw [List.getElem_append_right (by simp)]; simp
  have hstep := listNext_getElem ([v] ++ M ++ [u]) hnd hmem (1 + M.length) hi
  rw [hgetu] at hstep
  have hmod : (1 + M.length + 1) % ([v] ++ M ++ [u]).length = 0 := by
    have : 1 + M.length + 1 = ([v] ++ M ++ [u]).length := by simp; omega
    rw [this, Nat.mod_self]
  simp only [hmod] at hstep
  simpa using hstep

lemma isSingleCycle_of_firstReturn_sub {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsingle : IsSingleCycle c)
    (P : α → Prop) (c' : Equiv.Perm { z : α // P z })
    (hstep : ∀ z : { z : α // P z }, ∃ k : ℕ, 1 ≤ k ∧ (c' z).1 = c^[k] z.1 ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] z.1)) :
    IsSingleCycle c' := by
  have hind : ∀ (n : ℕ) (a b : { z : α // P z }), c^[n] a.1 = b.1 →
      ∃ m : ℕ, c'^[m] a = b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hnab
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, Subtype.ext hnab⟩
      · obtain ⟨k, hk1, hca, hskip⟩ := hstep a
        have hkn : k ≤ n := by
          by_contra hlt
          exact hskip n (by omega) (by omega) (hnab ▸ b.2)
        have hrem : c^[n - k] (c' a).1 = b.1 := by
          rw [hca, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnab]
        obtain ⟨m, hm⟩ := ih (n - k) (by omega) (c' a) b hrem
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  intro a b
  obtain ⟨n, hn⟩ := hsingle a.1 b.1
  exact hind n a b hn

def listHeadD {α : Type*} (L : List α) (d : α) : α :=
  match L with
  | v :: _ => v
  | [] => d

lemma follow_four_markers {α : Type*} (c : Equiv.Perm α) (P : α → Prop)
    (A B C D : List α) (ma mb mc md : α)
    (hna : ¬ P ma) (hnb : ¬ P mb) (hnc : ¬ P mc) (hnd_m : ¬ P md)
    (hca : c ma = listHeadD A mb)
    (hcb : c mb = listHeadD B mc)
    (hcc : c mc = listHeadD C md)
    (hcd : c md = listHeadD D ma)
    (v : α) (rest : List α) (hABCD : A ++ B ++ C ++ D = v :: rest) :
    ∃ k : ℕ, 1 ≤ k ∧ c^[k] ma = v ∧ ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] ma) := by
  cases A with
  | cons a1 A' =>
    simp only [List.cons_append, List.cons.injEq] at hABCD
    exact ⟨1, le_rfl, by simp [listHeadD, hca, hABCD.1], fun j hj1 hj2 => by omega⟩
  | nil =>
    cases B with
    | cons b1 B' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
      refine ⟨2, by omega, ?_, fun j hj1 hj2 => ?_⟩
      · change c (c ma) = v; simp [listHeadD] at hca hcb; rw [hca, hcb]; exact hABCD.1
      · have hj1' : j = 1 := by omega
        subst hj1'; simp [listHeadD, Function.iterate_one, hca, hnb]
    | nil =>
      cases C with
      | cons c1 C' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
        refine ⟨3, by omega, by simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hABCD.1], fun j hj1 hj2 => ?_⟩
        have : j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl
        · simp [listHeadD, hca, hnb]
        · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hnc]
      | nil =>
        cases D with
        | cons d1 D' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hABCD
          refine ⟨4, by omega, by simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hcd, hABCD.1], fun j hj1 hj2 => ?_⟩
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl
          · simp [listHeadD, hca, hnb]
          · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hnc]
          · simp [listHeadD, Function.iterate_succ_apply, hca, hcb, hcc, hnd_m]
        | nil => simp at hABCD

/-- Generic cyclic-next in `L = Pre ++ [u] ++ Post`: equals `head(Post ++ Pre ++ [u])`! -/
lemma listNext_emb_eq_head {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (W' : List β) (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W')
    (emb : β → γ) (hemb : Function.Injective emb)
    (Pre Post : List γ) (u v : β) (rest : List γ)
    (hmap : W'.map emb = Pre ++ [emb u] ++ Post)
    (hhead : Post ++ Pre ++ [emb u] = emb v :: rest) :
    listNext W' hnd' hmem' u = v := by
  have hlen : W'.length = (Pre ++ [emb u] ++ Post).length := by
    rw [← hmap, List.length_map]
  have hi : Pre.length < W'.length := by rw [hlen]; simp
  have hgu : W'[Pre.length]'hi = u := by
    apply hemb
    have h1 : (Pre ++ [emb u] ++ Post)[Pre.length]'(by simp) = emb u := by simp
    calc emb (W'[Pre.length]'hi)
        = (W'.map emb)[Pre.length]'(by rw [List.length_map]; exact hi) := (List.getElem_map _).symm
      _ = (Pre ++ [emb u] ++ Post)[Pre.length]'(by simp) := by simp [hmap]
      _ = emb u := h1
  have hstep := listNext_getElem W' hnd' hmem' Pre.length hi
  rw [hgu] at hstep
  rw [hstep]
  apply hemb
  have hnext_lt : (Pre.length + 1) % W'.length < W'.length := Nat.mod_lt _ (by omega)
  have hgm : emb (W'[(Pre.length + 1) % W'.length]'hnext_lt) =
      (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt) :=
    (List.getElem_map _).symm
  rw [hgm]
  cases Post with
  | cons p0 Post' =>
    have hp0 : p0 = emb v := by simp at hhead; exact hhead.1
    have hmod : (Pre.length + 1) % W'.length = Pre.length + 1 := Nat.mod_eq_of_lt (by rw [hlen]; simp)
    have h1 : (Pre ++ [emb u] ++ (p0 :: Post'))[Pre.length + 1]'(by simp) = emb v := by
      simp [List.append_assoc, hp0]
    calc (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt)
        = (Pre ++ [emb u] ++ (p0 :: Post'))[Pre.length + 1]'(by simp) := by simp [hmap, hmod]
      _ = emb v := h1
  | nil =>
    have hmod : (Pre.length + 1) % W'.length = 0 := by
      have : Pre.length + 1 = W'.length := by rw [hlen]; simp
      rw [this, Nat.mod_self]
    have h0_lt : 0 < W'.length := by omega
    have hmod_get : (W'.map emb)[(Pre.length + 1) % W'.length]'(by rw [List.length_map]; exact hnext_lt) =
        (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt) := by simp only [hmod]
    rw [hmod_get]
    cases Pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hhead
      have h1 : ([] ++ [emb u] ++ [])[0]'(by simp) = emb v := by simp [hhead.1]
      calc (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt)
          = ([] ++ [emb u] ++ [])[0]'(by simp) := by simp [hmap]
        _ = emb v := h1
    | cons a0 Pre' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hhead
      have h1 : ((a0 :: Pre') ++ [emb u] ++ [])[0]'(by simp) = emb v := by simp [hhead.1]
      calc (W'.map emb)[0]'(by rw [List.length_map]; exact h0_lt)
          = ((a0 :: Pre') ++ [emb u] ++ [])[0]'(by simp) := by simp [hmap]
        _ = emb v := h1

/-- Opaque helper so Lean never unfolds `List.pmap` inside `wordCorner_cut_isSingleCycle`. -/
lemma wordCorner_cut_isSingleCycle_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (sa sb : Bool)
    (U V X Y W1 : List (ι × Bool))
    (hW1 : W1 = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y)
    (hnd1 : W1.Nodup) (hmem1 : ∀ x, x ∈ W1)
    (hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1))
    (W' : List ({ i : ι // i ≠ a ∧ i ≠ b } × Bool))
    (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W')
    (hW'_map : W'.map (fun z => (z.1.1, z.2)) = Y ++ X ++ V ++ U) :
    IsSingleCycle (wordCorner W' hnd' hmem') := by
  let ι' := { i : ι // i ≠ a ∧ i ≠ b }
  let emb : ι' × Bool → ι × Bool := fun z => (z.1.1, z.2)
  let m0 : ι × Bool := (a, sa)
  let m1 : ι × Bool := (b, sb)
  let m2 : ι × Bool := (a, !sa)
  let m3 : ι × Bool := (b, !sb)
  let L := Y ++ X ++ V ++ U
  have hW'_mapL : W'.map emb = L := hW'_map
  have hP_all : ∀ z ∈ L, z.1 ≠ a ∧ z.1 ≠ b := by
    intro z hz
    have hz' : z ∈ W'.map emb := hW'_mapL.symm ▸ hz
    rcases List.mem_map.mp hz' with ⟨z', _, rfl⟩
    exact z'.1.2
  have hemb_inj : Function.Injective emb := by
    intro z1 z2 h; rcases z1 with ⟨⟨i1, h1⟩, b1⟩; rcases z2 with ⟨⟨i2, h2⟩, b2⟩
    simp [emb] at h; rcases h with ⟨rfl, rfl⟩; rfl
  let P : ι × Bool → Prop := fun w => w.1 ≠ a ∧ w.1 ≠ b
  let eSub : (ι' × Bool) ≃ { w : ι × Bool // P w } :=
    { toFun := fun z => ⟨emb z, z.1.2⟩
      invFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
      left_inv := fun ⟨⟨i, hi⟩, s⟩ => rfl
      right_inv := fun ⟨⟨i, s⟩, hw⟩ => rfl }
  set c := wordCorner W1 hnd1 hmem1
  set c' := wordCorner W' hnd' hmem'
  have hm_notP : ¬ P m0 ∧ ¬ P m1 ∧ ¬ P m2 ∧ ¬ P m3 := by simp [P, m0, m1, m2, m3]
  have hc_m0 : c m0 = listHeadD X m3 := by
    change listNext W1 hnd1 hmem1 (flipLit m0) = _
    have hfl : flipLit m0 = m2 := rfl; rw [hfl]
    cases X with
    | nil => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V) Y m2 m3 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v X' => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V) (X' ++ [m3] ++ Y) m2 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m3 : c m3 = listHeadD V m2 := by
    change listNext W1 hnd1 hmem1 (flipLit m3) = _
    have hfl : flipLit m3 = m1 := by simp [flipLit, m1, m3]
    rw [hfl]
    cases V with
    | nil => exact listNext_succ_of_append W1 ([m0] ++ U) (X ++ [m3] ++ Y) m1 m2 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v V' => exact listNext_succ_of_append W1 ([m0] ++ U) (V' ++ [m2] ++ X ++ [m3] ++ Y) m1 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m2 : c m2 = listHeadD U m1 := by
    change listNext W1 hnd1 hmem1 (flipLit m2) = _
    have hfl : flipLit m2 = m0 := by simp [flipLit, m0, m2]
    rw [hfl]
    cases U with
    | nil => exact listNext_succ_of_append W1 [] (V ++ [m2] ++ X ++ [m3] ++ Y) m0 m1 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v U' => exact listNext_succ_of_append W1 [] (U' ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ Y) m0 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hc_m1 : c m1 = listHeadD Y m0 := by
    change listNext W1 hnd1 hmem1 (flipLit m1) = _
    have hfl : flipLit m1 = m3 := rfl; rw [hfl]
    cases Y with
    | nil => exact listNext_last_of_cons W1 (U ++ [m1] ++ V ++ [m2] ++ X) m0 m3 hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
    | cons v Y' => exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ X) Y' m3 v hnd1 hmem1 (by rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc])
  have hsingle_sub : IsSingleCycle (eSub.symm.trans (c'.trans eSub)) := by
    apply isSingleCycle_of_firstReturn_sub c hsingle1 P (eSub.symm.trans (c'.trans eSub))
    intro w
    let z : ι' × Bool := eSub.symm w
    let u : ι' × Bool := flipLit z
    have hfl_w : flipLit w.1 = emb u := rfl
    have huL : emb u ∈ L := hW'_mapL ▸ List.mem_map_of_mem (hmem' u)
    have hmarker_ret : ∀ (Pre Post A B C D : List (ι × Bool)) (ma mb mc md : ι × Bool),
        L = Pre ++ [emb u] ++ Post →
        Post ++ Pre ++ [emb u] = A ++ B ++ C ++ D →
        ¬ P ma → ¬ P mb → ¬ P mc → ¬ P md →
        c w.1 = ma →
        c ma = listHeadD A mb →
        c mb = listHeadD B mc →
        c mc = listHeadD C md →
        c md = listHeadD D ma →
        ∃ k : ℕ, 1 ≤ k ∧ ((eSub.symm.trans (c'.trans eSub)) w).1 = c^[k] w.1 ∧
          ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] w.1) := by
      intro Pre Post A B C D ma mb mc md hLsplit hcyc hna hnb hnc hnd_m hcw hca hcb hcc hcd
      have hne : A ++ B ++ C ++ D ≠ [] := by rw [← hcyc]; simp
      obtain ⟨v, rest, hseq⟩ := List.exists_cons_of_ne_nil hne
      have hvL : v ∈ L := by
        have hv_mem : v ∈ Post ++ Pre ++ [emb u] := by rw [hcyc, hseq]; exact List.mem_cons_self
        rw [hLsplit]
        simp only [List.mem_append] at hv_mem ⊢
        rcases hv_mem with (h | h) | h
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      let v' : ι' × Bool := eSub.symm ⟨v, hP_all v hvL⟩
      have hv_emb : emb v' = v := rfl
      have hv_eq : listNext W' hnd' hmem' u = v' :=
        listNext_emb_eq_head W' hnd' hmem' emb hemb_inj Pre Post u v' rest
          (hW'_mapL.trans hLsplit) (by rw [hcyc, hseq, hv_emb])
      obtain ⟨k, hk1, hcm, hskip⟩ := follow_four_markers c P A B C D ma mb mc md
        hna hnb hnc hnd_m hca hcb hcc hcd v rest hseq
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · have hstep : ((eSub.symm.trans (c'.trans eSub)) w).1 = emb (listNext W' hnd' hmem' u) := rfl
        rw [hstep, hv_eq, hv_emb, Function.iterate_succ_apply, hcw, hcm]
      · intro j hj1 hj2
        cases j with
        | zero => omega
        | succ j' =>
          rw [Function.iterate_succ_apply, hcw]
          by_cases hj'0 : j' = 0
          · subst hj'0; simpa using hna
          · exact hskip j' (by omega) (by omega)
    have hsingle_ret : ∀ (Pre Post : List (ι × Bool)) (v : ι × Bool) (hvL : v ∈ L),
        c w.1 = v → L = Pre ++ [emb u, v] ++ Post →
        ∃ k : ℕ, 1 ≤ k ∧ ((eSub.symm.trans (c'.trans eSub)) w).1 = c^[k] w.1 ∧
          ∀ j : ℕ, 1 ≤ j → j < k → ¬ P (c^[j] w.1) := by
      intro Pre Post v hvL hcw hLsplit
      let v' : ι' × Bool := eSub.symm ⟨v, hP_all v hvL⟩
      have hv_eq : listNext W' hnd' hmem' u = v' :=
        listNext_emb_eq_head W' hnd' hmem' emb hemb_inj Pre (v :: Post) u v' (Post ++ Pre ++ [emb u])
          (by rw [hW'_mapL, hLsplit]; simp [List.append_assoc]) (by simp [v', emb, eSub, List.append_assoc])
      exact ⟨1, le_rfl, by show emb (listNext W' hnd' hmem' u) = c w.1; rw [hv_eq]; exact hcw.symm,
        fun j hj1 hj2 => by omega⟩
    simp only [L, List.mem_append] at huL
    rcases huL with ((huY | huX) | huV) | huU
    · obtain ⟨y1, y2, hY⟩ := List.append_of_mem huY
      cases y2 with
      | cons v y2' =>
        exact hsingle_ret y1 (y2' ++ X ++ V ++ U) v (by simp [L, hY])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ y1) y2'
                (emb u) v hnd1 hmem1 (by rw [hW1, hY]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hY, List.append_assoc])
      | nil =>
        exact hmarker_ret y1 (X ++ V ++ U) X V U Y m0 m3 m2 m1
          (by simp [L, hY, List.append_assoc]) (by simp [hY, List.append_assoc])
          hm_notP.1 hm_notP.2.2.2 hm_notP.2.2.1 hm_notP.2.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m0; rw [hfl_w]
              exact listNext_last_of_cons W1 (U ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ y1) m0 (emb u) hnd1 hmem1
                (by rw [hW1, hY]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m0 hc_m3 hc_m2 hc_m1
    · obtain ⟨x1, x2, hX⟩ := List.append_of_mem huX
      cases x2 with
      | cons v x2' =>
        exact hsingle_ret (Y ++ x1) (x2' ++ V ++ U) v (by simp [L, hX])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ x1) (x2' ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hX]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hX, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ x1) (V ++ U) V U Y X m3 m2 m1 m0
          (by simp [L, hX, List.append_assoc]) (by simp [hX, List.append_assoc])
          hm_notP.2.2.2 hm_notP.2.2.1 hm_notP.2.1 hm_notP.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m3; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ V ++ [m2] ++ x1) Y (emb u) m3 hnd1 hmem1
                (by rw [hW1, hX]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m3 hc_m2 hc_m1 hc_m0
    · obtain ⟨v1, v2, hV⟩ := List.append_of_mem huV
      cases v2 with
      | cons v v2' =>
        exact hsingle_ret (Y ++ X ++ v1) (v2' ++ U) v (by simp [L, hV])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ v1) (v2' ++ [m2] ++ X ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hV]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hV, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ X ++ v1) U U Y X V m2 m1 m0 m3
          (by simp [L, hV, List.append_assoc]) (by simp [hV, List.append_assoc])
          hm_notP.2.2.1 hm_notP.2.1 hm_notP.1 hm_notP.2.2.2
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m2; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ U ++ [m1] ++ v1) (X ++ [m3] ++ Y) (emb u) m2 hnd1 hmem1
                (by rw [hW1, hV]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m2 hc_m1 hc_m0 hc_m3
    · obtain ⟨u1, u2, hU⟩ := List.append_of_mem huU
      cases u2 with
      | cons v u2' =>
        exact hsingle_ret (Y ++ X ++ V ++ u1) u2' v (by simp [L, hU])
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = v; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ u1) (u2' ++ [m1] ++ V ++ [m2] ++ X ++ [m3] ++ Y)
                (emb u) v hnd1 hmem1 (by rw [hW1, hU]; simp [m0, m1, m2, m3, List.append_assoc]))
          (by simp [L, hU, List.append_assoc])
      | nil =>
        exact hmarker_ret (Y ++ X ++ V ++ u1) [] Y X V U m1 m0 m3 m2
          (by simp [L, hU, List.append_assoc]) (by simp [hU, List.append_assoc])
          hm_notP.2.1 hm_notP.1 hm_notP.2.2.2 hm_notP.2.2.1
          (by change listNext W1 hnd1 hmem1 (flipLit w.1) = m1; rw [hfl_w]
              exact listNext_succ_of_append W1 ([m0] ++ u1) (V ++ [m2] ++ X ++ [m3] ++ Y) (emb u) m1 hnd1 hmem1
                (by rw [hW1, hU]; simp [m0, m1, m2, m3, List.append_assoc]))
          hc_m1 hc_m0 hc_m3 hc_m2
  intro z1 z2
  obtain ⟨n, hn⟩ := hsingle_sub (eSub z1) (eSub z2)
  refine ⟨n, ?_⟩
  have hconj : ∀ m z, (eSub.symm.trans (c'.trans eSub))^[m] (eSub z) = eSub (c'^[m] z) := by
    intro m; induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
  rw [hconj] at hn
  exact eSub.injective hn

lemma wordCorner_cut_isSingleCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (sa sb : Bool)
    (U V X Y : List (ι × Bool))
    (W1 : List (ι × Bool))
    (hW1 : W1 = [(a, sa)] ++ U ++ [(b, sb)] ++ V ++ [(a, !sa)] ++ X ++ [(b, !sb)] ++ Y)
    (hnd1 : W1.Nodup) (hmem1 : ∀ x, x ∈ W1)
    (hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1)) :
    let ι' := { i : ι // i ≠ a ∧ i ≠ b }
    let emb : ι' × Bool → ι × Bool := fun z => (z.1.1, z.2)
    ∃ (W' : List (ι' × Bool)) (hnd' : W'.Nodup) (hmem' : ∀ z, z ∈ W'),
      W'.map emb = Y ++ X ++ V ++ U ∧
      IsSingleCycle (wordCorner W' hnd' hmem') := by
  intro ι' emb
  let m0 : ι × Bool := (a, sa)
  let m1 : ι × Bool := (b, sb)
  let m2 : ι × Bool := (a, !sa)
  let m3 : ι × Bool := (b, !sb)
  have hperm_main : W1.Perm ([m0, m1, m2, m3] ++ (Y ++ X ++ V ++ U)) := by
    have h1 : W1 = m0 :: (U ++ m1 :: (V ++ m2 :: (X ++ m3 :: Y))) := by
      rw [hW1]; simp [m0, m1, m2, m3, List.append_assoc]
    rw [h1]
    apply List.Perm.cons
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have h2 : U ++ (V ++ m2 :: (X ++ m3 :: Y)) = (U ++ V) ++ m2 :: (X ++ m3 :: Y) := by
      simp [List.append_assoc]
    rw [h2]
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have h3 : (U ++ V) ++ (X ++ m3 :: Y) = ((U ++ V) ++ X) ++ m3 :: Y := by
      simp [List.append_assoc]
    rw [h3]
    refine List.Perm.trans List.perm_middle ?_
    apply List.Perm.cons
    have hUVXY : (((U ++ V) ++ X) ++ Y).Perm (Y ++ (X ++ (V ++ U))) := by
      refine List.Perm.trans List.perm_append_comm ?_
      apply List.Perm.append_left
      refine List.Perm.trans List.perm_append_comm ?_
      apply List.Perm.append_left
      exact List.perm_append_comm
    simpa [List.append_assoc] using hUVXY
  have hP_all : ∀ z ∈ Y ++ X ++ V ++ U, z.1 ≠ a ∧ z.1 ≠ b := by
    intro z hz
    have hnd_perm : ([m0, m1, m2, m3] ++ (Y ++ X ++ V ++ U)).Nodup := (hperm_main.nodup_iff).mp hnd1
    have hdisj := (List.nodup_append.mp hnd_perm).2.2
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · rcases z with ⟨zi, zb⟩; dsimp at ha; subst ha
      have : (zi, zb) = m0 ∨ (zi, zb) = m2 := by cases zb <;> cases sa <;> simp [m0, m2]
      rcases this with h | h
      · exact hdisj m0 (by simp) (zi, zb) hz h.symm
      · exact hdisj m2 (by simp) (zi, zb) hz h.symm
    · rcases z with ⟨zi, zb⟩; dsimp at hb; subst hb
      have : (zi, zb) = m1 ∨ (zi, zb) = m3 := by cases zb <;> cases sb <;> simp [m1, m3]
      rcases this with h | h
      · exact hdisj m1 (by simp) (zi, zb) hz h.symm
      · exact hdisj m3 (by simp) (zi, zb) hz h.symm
  let L := Y ++ X ++ V ++ U
  let W' : List (ι' × Bool) := L.pmap (fun z hz => (⟨z.1, hP_all z hz⟩, z.2)) (fun _ h => h)
  have hW'_map : W'.map emb = L := by
    dsimp [W', emb]; rw [List.map_pmap]
    simpa using List.pmap_eq_map (p := fun z => z ∈ L) (f := fun z _ => z) (fun _ h => h)
  have hemb_inj : Function.Injective emb := by
    intro z1 z2 h; rcases z1 with ⟨⟨i1, h1⟩, b1⟩; rcases z2 with ⟨⟨i2, h2⟩, b2⟩
    simp [emb] at h; rcases h with ⟨rfl, rfl⟩; rfl
  have hL_nd : L.Nodup := (List.nodup_append.mp ((hperm_main.nodup_iff).mp hnd1)).2.1
  have hnd' : W'.Nodup := List.Nodup.of_map emb (hW'_map ▸ hL_nd)
  have hmem' : ∀ z : ι' × Bool, z ∈ W' := by
    intro z
    have hzW1 : emb z ∈ W1 := hmem1 (emb z)
    have hzL : emb z ∈ L := by
      rw [hW1] at hzW1
      simp only [L, List.mem_append, List.mem_singleton] at hzW1 ⊢
      rcases hzW1 with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact absurd (congrArg Prod.fst h) z.1.2.1
      · right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.2
      · left; right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.1
      · left; left; right; exact h
      · exact absurd (congrArg Prod.fst h) z.1.2.2
      · left; left; left; exact h
    rw [← hW'_map] at hzL
    rcases List.mem_map.mp hzL with ⟨z', hz', heq⟩
    exact hemb_inj heq ▸ hz'
  exact ⟨W', hnd', hmem', hW'_map,
    wordCorner_cut_isSingleCycle_aux a b sa sb U V X Y W1 hW1 hnd1 hmem1 hsingle1 W' hnd' hmem' hW'_map⟩

/-- Brahana Word Normalization: every single-cycle orientable word on `n` generators
has `Even n` and is carried by a `MulEquiv` to a conjugate of `surfaceRelator (n / 2)`. -/
theorem brahana_normalize : ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = n) (W : List (ι × Bool))
    (hnd : W.Nodup) (hmem : ∀ x, x ∈ W)
    (hsingle : IsSingleCycle (wordCorner W hnd hmem)),
    Even n ∧ ∃ (Φ : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool))
      (t : FreeGroup (Fin (n / 2) × Bool)),
      Φ (evalWord W) = t * surfaceRelator (n / 2) * t⁻¹ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι _ _ hcard W hnd hmem hsingle
    by_cases hn0 : n = 0
    · subst hn0
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      haveI : IsEmpty (Fin 0 × Bool) := ⟨fun x => Fin.elim0 x.1⟩
      have hW0 : W = [] := by
        cases W with
        | nil => rfl
        | cons x _ => exact IsEmpty.elim inferInstance x.1
      refine ⟨⟨0, rfl⟩, FreeGroup.freeGroupCongr (Equiv.equivOfIsEmpty _ _), 1, ?_⟩
      simp [hW0, evalWord, surfaceRelator]
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      have hlen : W.length = 2 := by
        have h1 : W.toFinset.card = W.length := List.toFinset_card_of_nodup hnd
        have h2 : W.toFinset = Finset.univ := by ext x; simp [hmem x]
        rw [← h1, h2, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, hcard]
      have hfix : ∀ x : ι × Bool, wordCorner W hnd hmem x = x := by
        intro x
        have hlt : W.idxOf (flipLit x) < W.length := List.idxOf_lt_length_iff.mpr (hmem _)
        have hlt2 : W.idxOf x < W.length := List.idxOf_lt_length_iff.mpr (hmem _)
        have hne : W.idxOf (flipLit x) ≠ W.idxOf x := by
          intro h
          have h1 : flipLit x = x := by
            have g1 : W[W.idxOf (flipLit x)]'hlt = flipLit x := List.getElem_idxOf hlt
            have g2 : W[W.idxOf x]'hlt2 = x := List.getElem_idxOf hlt2
            calc flipLit x = W[W.idxOf (flipLit x)]'hlt := g1.symm
              _ = W[W.idxOf x]'hlt2 := by congr 1
              _ = x := g2
          rcases x with ⟨_, b⟩; cases b <;> simp [flipLit] at h1
        have hnext_eq : (W.idxOf (flipLit x) + 1) % W.length = W.idxOf x := by
          have h1 : W.idxOf (flipLit x) < 2 := by omega
          have h2 : W.idxOf x < 2 := by omega
          rw [hlen]; omega
        change listNext W hnd hmem (flipLit x) = x
        have hgf : W[W.idxOf (flipLit x)]'hlt = flipLit x := List.getElem_idxOf hlt
        conv_lhs => rw [← hgf]
        rw [listNext_getElem W hnd hmem (W.idxOf (flipLit x)) hlt]
        simp only [hnext_eq, List.getElem_idxOf]
      obtain ⟨m, hm⟩ := hsingle (i, false) (i, true)
      have hiter_id : ∀ k, (wordCorner W hnd hmem)^[k] (i, false) = (i, false) := fun k =>
        Function.IsFixedPt.iterate (hfix (i, false)) k
      rw [hiter_id m] at hm
      simp at hm
    have hn2 : 2 ≤ n := by omega
    have hcard2 : 2 ≤ Fintype.card ι := by omega
    have hnopin : ∀ x : ι × Bool, listNext W hnd hmem x ≠ flipLit x := by
      intro x hbad
      have hfix : wordCorner W hnd hmem (flipLit x) = flipLit x := by
        change listNext W hnd hmem (flipLit (flipLit x)) = flipLit x
        have hfl : flipLit (flipLit x) = x := flipLit.left_inv x
        rw [hfl, hbad]
      have hother : ∃ y : ι × Bool, y ≠ flipLit x := ⟨x, fun h => by
        rcases x with ⟨_, b⟩; cases b <;> simp [flipLit] at h⟩
      obtain ⟨y, hy⟩ := hother
      obtain ⟨m, hm⟩ := hsingle (flipLit x) y
      have : (wordCorner W hnd hmem)^[m] (flipLit x) = flipLit x :=
        Function.IsFixedPt.iterate hfix m
      exact hy (hm.symm.trans this)
    obtain ⟨a, b, sa, sb, U, V, X, Y, P, Q, hab, hPQ, hQP⟩ :=
      exists_linked_split hcard2 W hnd hmem hnopin
    let W1 := Q ++ P
    have hnd1 : W1.Nodup := by
      have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
      exact (hperm.nodup_iff).mp hnd
    have hmem1 : ∀ x, x ∈ W1 := fun x => by
      have hperm : W.Perm W1 := by rw [hPQ]; exact List.perm_append_comm
      exact hperm.subset (hmem x)
    have hsingle1 : IsSingleCycle (wordCorner W1 hnd1 hmem1) := by
      have heq : wordCorner W1 hnd1 hmem1 = wordCorner W hnd hmem := by
        unfold wordCorner; congr 1
        subst hPQ
        exact listNext_rotate P Q hnd hmem hnd1 hmem1
      rw [heq]; exact hsingle
    obtain ⟨W', hnd', hmem', hW'_map, hsingle'⟩ :=
      wordCorner_cut_isSingleCycle a b hab sa sb U V X Y W1 hQP hnd1 hmem1 hsingle1
    let ι' := { i : ι // i ≠ a ∧ i ≠ b }
    have hcard' : Fintype.card ι' = n - 2 := by
      have h1 : Fintype.card ι' = (Finset.univ.filter fun i : ι => i ≠ a ∧ i ≠ b).card :=
        Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun i : ι => i ≠ a ∧ i ≠ b) = (Finset.univ : Finset ι) \ {a, b} := by
        ext i; simp [not_or]
      have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset ι))
      rw [Finset.card_pair hab] at h3
      rw [h1, h2]; simp only [Finset.card_univ] at h3; omega
    obtain ⟨heven', Φ', t', hΦ'⟩ := ih (n - 2) (by omega) hcard' W' hnd' hmem' hsingle'
    refine ⟨by rcases heven' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩, ?_⟩
    let fSign : ι → FreeGroup ι := fun c =>
      if c = a then (if sa then (FreeGroup.of a)⁻¹ else FreeGroup.of a)
      else if c = b then (if sb then (FreeGroup.of b)⁻¹ else FreeGroup.of b)
      else FreeGroup.of c
    let Ψ_sign : FreeGroup ι ≃* FreeGroup ι :=
      { toFun := FreeGroup.lift fSign
        invFun := FreeGroup.lift fSign
        left_inv := fun w => by
          have hcomp : (FreeGroup.lift fSign).comp (FreeGroup.lift fSign) = MonoidHom.id _ := by
            apply FreeGroup.ext_hom; intro c
            simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
            have hfc : FreeGroup.lift fSign (FreeGroup.of c) = fSign c := by simp
            rw [hfc]; dsimp [fSign]
            by_cases hca : c = a
            · subst hca; cases sa <;> simp [fSign]
            · by_cases hcb : c = b
              · subst hcb; cases sb <;> simp [fSign, hca]
              · simp [fSign, hca, hcb]
          exact DFunLike.congr_fun hcomp w
        right_inv := fun w => by
          have hcomp : (FreeGroup.lift fSign).comp (FreeGroup.lift fSign) = MonoidHom.id _ := by
            apply FreeGroup.ext_hom; intro c
            simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
            have hfc : FreeGroup.lift fSign (FreeGroup.of c) = fSign c := by simp
            rw [hfc]; dsimp [fSign]
            by_cases hca : c = a
            · subst hca; cases sa <;> simp [fSign]
            · by_cases hcb : c = b
              · subst hcb; cases sb <;> simp [fSign, hca]
              · simp [fSign, hca, hcb]
          exact DFunLike.congr_fun hcomp w
        map_mul' := fun w1 w2 => (FreeGroup.lift fSign).map_mul w1 w2 }
    have hfix_list : ∀ (L0 : List (ι × Bool)), (∀ z ∈ L0, z.1 ≠ a ∧ z.1 ≠ b) →
        ∀ (φ : FreeGroup ι →* FreeGroup ι), (∀ c, c ≠ a → c ≠ b → φ (FreeGroup.of c) = FreeGroup.of c) →
        φ (evalWord L0) = evalWord L0 := by
      intro L0 hL0 φ hφ
      induction L0 with
      | nil => simp [evalWord]
      | cons z L0' ihL =>
        have hcons : evalWord (z :: L0') = evalLit z * evalWord L0' := by simp [evalWord]
        rw [hcons, map_mul]
        have hz := hL0 z List.mem_cons_self
        have hlit : φ (evalLit z) = evalLit z := by
          rcases z with ⟨zi, zb⟩; cases zb
          · exact hφ zi hz.1 hz.2
          · simp [evalLit, map_inv, hφ zi hz.1 hz.2]
        rw [hlit, ihL (fun w hw => hL0 w (List.mem_cons_of_mem _ hw))]
    have hP_blocks : ∀ z ∈ Y ++ X ++ V ++ U, z.1 ≠ a ∧ z.1 ≠ b := by
      intro z hz
      rw [← hW'_map] at hz
      rcases List.mem_map.mp hz with ⟨z', _, rfl⟩
      exact z'.1.2
    have hU_P : ∀ z ∈ U, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hV_P : ∀ z ∈ V, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hX_P : ∀ z ∈ X, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    have hY_P : ∀ z ∈ Y, z.1 ≠ a ∧ z.1 ≠ b := fun z hz => hP_blocks z (by simp [hz])
    let Ψ_handle := handleAutom a b hab (evalWord U) (evalWord V) (evalWord X)
      (hfix_list U hU_P) (hfix_list V hV_P) (hfix_list X hX_P)
    have hΨ1 : Ψ_sign (evalWord W1) =
        FreeGroup.of a * evalWord U * FreeGroup.of b * evalWord V *
        (FreeGroup.of a)⁻¹ * evalWord X * (FreeGroup.of b)⁻¹ * evalWord Y := by
      have hsign_fix : ∀ c, c ≠ a → c ≠ b → (Ψ_sign : FreeGroup ι →* FreeGroup ι) (FreeGroup.of c) = FreeGroup.of c := by
        intro c hca hcb; show FreeGroup.lift fSign (FreeGroup.of c) = FreeGroup.of c; simp [fSign, hca, hcb]
      change Ψ_sign.toMonoidHom (evalWord (Q ++ P)) = _
      rw [hQP]
      simp only [evalWord_append, map_mul]
      rw [hfix_list U hU_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list V hV_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list X hX_P Ψ_sign.toMonoidHom hsign_fix,
          hfix_list Y hY_P Ψ_sign.toMonoidHom hsign_fix]
      have ha_pos : Ψ_sign.toMonoidHom (evalWord [(a, sa)]) = FreeGroup.of a := by
        cases sa <;> simp [evalWord, evalLit, Ψ_sign, fSign]
      have ha_neg : Ψ_sign.toMonoidHom (evalWord [(a, !sa)]) = (FreeGroup.of a)⁻¹ := by
        cases sa <;> simp [evalWord, evalLit, Ψ_sign, fSign]
      have hb_pos : Ψ_sign.toMonoidHom (evalWord [(b, sb)]) = FreeGroup.of b := by
        cases sb <;> simp [evalWord, evalLit, Ψ_sign, fSign, hab.symm]
      have hb_neg : Ψ_sign.toMonoidHom (evalWord [(b, !sb)]) = (FreeGroup.of b)⁻¹ := by
        cases sb <;> simp [evalWord, evalLit, Ψ_sign, fSign, hab.symm]
      rw [ha_pos, ha_neg, hb_pos, hb_neg]
    have hΨ2 : Ψ_handle (Ψ_sign (evalWord W1)) =
        (evalWord X * evalWord V * evalWord U) *
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ *
          evalWord (Y ++ X ++ V ++ U)) *
        (evalWord X * evalWord V * evalWord U)⁻¹ := by
      rw [hΨ1]
      have hfixH : ∀ c, c ≠ a → c ≠ b → Ψ_handle.toMonoidHom (FreeGroup.of c) = FreeGroup.of c := by
        intro c hca hcb; simp [Ψ_handle, handleAutom, hca, hcb]
      have hHa : Ψ_handle.toMonoidHom (FreeGroup.of a) =
          (evalWord X * evalWord V * evalWord U) * FreeGroup.of a * (evalWord U)⁻¹ := by
        simp [Ψ_handle, handleAutom]
      have hHb : Ψ_handle.toMonoidHom (FreeGroup.of b) =
          FreeGroup.of b * (evalWord V * evalWord U)⁻¹ := by
        simp [Ψ_handle, handleAutom, hab.symm]
      change Ψ_handle.toMonoidHom _ = _
      simp only [map_mul, map_inv, hHa, hHb,
        hfix_list U hU_P Ψ_handle.toMonoidHom hfixH,
        hfix_list V hV_P Ψ_handle.toMonoidHom hfixH,
        hfix_list X hX_P Ψ_handle.toMonoidHom hfixH,
        hfix_list Y hY_P Ψ_handle.toMonoidHom hfixH,
        evalWord_append]
      group
    let g' := (n - 2) / 2
    have hg_eq : n / 2 = g' + 1 := by omega
    let shiftIdx : Fin g' × Bool → Fin (n / 2) × Bool := fun (i, s) =>
      (⟨i.1 + 1, by omega⟩, s)
    let shiftHom : FreeGroup (Fin g' × Bool) →* FreeGroup (Fin (n / 2) × Bool) :=
      FreeGroup.map shiftIdx
    let t_shift : FreeGroup (Fin (n / 2) × Bool) := shiftHom t'
    let a0 : FreeGroup (Fin (n / 2) × Bool) := FreeGroup.of (⟨0, by omega⟩, false)
    let b0 : FreeGroup (Fin (n / 2) × Bool) := FreeGroup.of (⟨0, by omega⟩, true)
    let toFin : FreeGroup ι →* FreeGroup (Fin (n / 2) × Bool) :=
      FreeGroup.lift fun c =>
        if hca : c = a then t_shift * a0 * t_shift⁻¹
        else if hcb : c = b then t_shift * b0 * t_shift⁻¹
        else shiftHom (Φ' (FreeGroup.of ⟨c, hca, hcb⟩))
    let fromFin : FreeGroup (Fin (n / 2) × Bool) →* FreeGroup ι :=
      FreeGroup.lift fun (i, s) =>
        if hi : i.1 = 0 then
          (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
            (if s then FreeGroup.of b else FreeGroup.of a) *
            (FreeGroup.map Subtype.val (Φ'.symm t'))
        else
          FreeGroup.map Subtype.val (Φ'.symm (FreeGroup.of (⟨i.1 - 1, by omega⟩, s)))
    have hto_sub : ∀ w : FreeGroup ι', toFin (FreeGroup.map Subtype.val w) = shiftHom (Φ' w) := by
      have hcomp : toFin.comp (FreeGroup.map Subtype.val) = shiftHom.comp Φ'.toMonoidHom := by
        apply FreeGroup.ext_hom; intro c
        simp [toFin, c.2.1, c.2.2]
      exact fun w => DFunLike.congr_fun hcomp w
    have hfrom_shift : ∀ w : FreeGroup (Fin g' × Bool),
        fromFin (shiftHom w) = FreeGroup.map Subtype.val (Φ'.symm w) := by
      have hcomp : fromFin.comp shiftHom = (FreeGroup.map Subtype.val).comp Φ'.symm.toMonoidHom := by
        apply FreeGroup.ext_hom; rintro ⟨i, s⟩
        simp [shiftHom, shiftIdx, fromFin]
      exact fun w => DFunLike.congr_fun hcomp w
    have hlr : ∀ w : FreeGroup ι, fromFin (toFin w) = w := by
      have hcomp : fromFin.comp toFin = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro c
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        by_cases hca : c = a
        · subst hca
          have h1 : toFin (FreeGroup.of c) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
          rw [h1, map_mul, map_mul, map_inv, hfrom_shift t']
          have ha0 : fromFin a0 = (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
              FreeGroup.of c * FreeGroup.map Subtype.val (Φ'.symm t') := by simp [fromFin, a0]
          rw [ha0]; group
        · by_cases hcb : c = b
          · subst hcb
            have h1 : toFin (FreeGroup.of c) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hca]
            rw [h1, map_mul, map_mul, map_inv, hfrom_shift t']
            have hb0 : fromFin b0 = (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
                FreeGroup.of c * FreeGroup.map Subtype.val (Φ'.symm t') := by simp [fromFin, b0]
            rw [hb0]; group
          · have h1 : toFin (FreeGroup.of c) = shiftHom (Φ' (FreeGroup.of ⟨c, hca, hcb⟩)) := by
              simp [toFin, hca, hcb]
            rw [h1, hfrom_shift, Φ'.symm_apply_apply]; simp
      exact fun w => DFunLike.congr_fun hcomp w
    have hrl : ∀ w : FreeGroup (Fin (n / 2) × Bool), toFin (fromFin w) = w := by
      have hcomp : toFin.comp fromFin = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; rintro ⟨i, s⟩
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        by_cases hi : i.1 = 0
        · have hfi : fromFin (FreeGroup.of (i, s)) =
              (FreeGroup.map Subtype.val (Φ'.symm t'))⁻¹ *
              (if s then FreeGroup.of b else FreeGroup.of a) *
              (FreeGroup.map Subtype.val (Φ'.symm t')) := by simp [fromFin, hi]
          rw [hfi, map_mul, map_mul, map_inv, hto_sub, Φ'.apply_symm_apply]
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
          cases s
          · have hta : toFin (FreeGroup.of a) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
            simp only [Bool.false_eq_true, ite_false, hta, t_shift, a0, hi_eq]; group
          · have htb : toFin (FreeGroup.of b) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hab.symm]
            simp only [ite_true, htb, t_shift, b0, hi_eq]; group
        · have hfi : fromFin (FreeGroup.of (i, s)) =
              FreeGroup.map Subtype.val (Φ'.symm (FreeGroup.of (⟨i.1 - 1, by omega⟩, s))) := by
            simp [fromFin, hi]
          rw [hfi, hto_sub, Φ'.apply_symm_apply]
          simp only [shiftHom, FreeGroup.map.of, shiftIdx]
          have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
          have hi_lt : i.1 < n / 2 := i.2
          have hidx_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by dsimp; omega)
          rw [hidx_eq]
      exact fun w => DFunLike.congr_fun hcomp w
    let Ψ_ext : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool) :=
      { toFun := toFin, invFun := fromFin, left_inv := hlr, right_inv := hrl,
        map_mul' := fun w1 w2 => toFin.map_mul w1 w2 }
    let Φ : FreeGroup ι ≃* FreeGroup (Fin (n / 2) × Bool) := (Ψ_sign.trans Ψ_handle).trans Ψ_ext
    have hW'_eval : FreeGroup.map Subtype.val (evalWord W') = evalWord (Y ++ X ++ V ++ U) := by
      rw [← hW'_map]
      unfold evalWord
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨⟨ci, hc⟩, s⟩ _
      cases s <;> simp [evalLit]
    have hrel_split : a0 * b0 * a0⁻¹ * b0⁻¹ * shiftHom (surfaceRelator g') = surfaceRelator (n / 2) := by
      unfold surfaceRelator
      rw [map_list_prod, List.map_ofFn]
      have hlist : (List.ofFn fun i : Fin (n / 2) =>
          FreeGroup.of (i, false) * FreeGroup.of (i, true) *
          (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹) =
          (a0 * b0 * a0⁻¹ * b0⁻¹) ::
          (List.ofFn (shiftHom ∘ fun i : Fin g' =>
            FreeGroup.of (i, false) * FreeGroup.of (i, true) *
            (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹)) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          cases i with
          | zero => simp [a0, b0]
          | succ i =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ, Function.comp_def, map_mul, map_inv,
              shiftHom, FreeGroup.map.of, shiftIdx]
      rw [hlist, List.prod_cons]
    have hW_conj : evalWord W = evalWord P * evalWord W1 * (evalWord P)⁻¹ := by
      have : evalWord W = evalWord P * evalWord Q := by rw [hPQ, evalWord_append]
      have h1 : evalWord W1 = evalWord Q * evalWord P := evalWord_append Q P
      rw [this, h1]; group
    refine ⟨Φ, Φ (evalWord P) * Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift, ?_⟩
    rw [hW_conj, map_mul, map_mul, map_inv]
    have hΦW1 : Φ (evalWord W1) =
        Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift * surfaceRelator (n / 2) *
        (Ψ_ext (evalWord X * evalWord V * evalWord U) * t_shift)⁻¹ := by
      change Ψ_ext (Ψ_handle (Ψ_sign (evalWord W1))) = _
      rw [hΨ2, map_mul, map_mul, map_inv]
      have hmid : Ψ_ext (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ *
          evalWord (Y ++ X ++ V ++ U)) = t_shift * surfaceRelator (n / 2) * t_shift⁻¹ := by
        rw [← hW'_eval, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
        change toFin (FreeGroup.of a) * toFin (FreeGroup.of b) * (toFin (FreeGroup.of a))⁻¹ *
            (toFin (FreeGroup.of b))⁻¹ * toFin (FreeGroup.map Subtype.val (evalWord W')) = _
        have hta : toFin (FreeGroup.of a) = t_shift * a0 * t_shift⁻¹ := by simp [toFin]
        have htb : toFin (FreeGroup.of b) = t_shift * b0 * t_shift⁻¹ := by simp [toFin, hab.symm]
        rw [hta, htb, hto_sub, hΦ', map_mul, map_mul, map_inv]
        conv_rhs => rw [← hrel_split]
        dsimp only [t_shift, g']
        group
      rw [hmid]; group
    rw [hΦW1]; group


end Brahana

/-! ### Part 4: Glue — From Single-Cycle Ribbon & Cycle Merging to Even-Genus Surface Group -/

section FinalGlue

lemma surfaceGroup_zero_subsingleton' : Subsingleton (surfaceGroup 0) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  have hx : x = 1 := by
    induction x using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  have hy : y = 1 := by
    induction y using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  rw [hx, hy]

lemma even_card_of_fpf_involution {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x) :
    Even (Fintype.card α) := by
  have h := involution_numCycles p hp_inv
  have hfix : (Finset.univ.filter fun x : α => p x = x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; exact hp_fix x
  rw [hfix, add_zero] at h
  exact ⟨numCycles p, by omega⟩

lemma ribbon_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hcard : Fintype.card α = 2) :
    numCycles σ = 2 ∧ Nonempty (RibbonGroup p σ ≃* surfaceGroup 0) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := hne
  have hpair : ({x, p x} : Finset α) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair (hp_fix x).symm, Finset.card_univ, hcard]
  have hcases : ∀ y : α, y = x ∨ y = p x := by
    intro y
    have hy : y ∈ ({x, p x} : Finset α) := hpair.symm ▸ Finset.mem_univ y
    simpa using hy
  have hσ_id : ∀ y : α, σ y = y := by
    have hpx : (p.trans σ) x = p x := by
      rcases hcases ((p.trans σ) x) with h | h
      · exfalso
        obtain ⟨n, hn⟩ := hsingle x (p x)
        have hiter : (p.trans σ)^[n] x = x := Function.IsFixedPt.iterate h n
        exact hp_fix x (hn.symm.trans hiter)
      · exact h
    have hσpx : σ (p x) = p x := hpx
    have hσx : σ x = x := by
      rcases hcases (σ x) with h | h
      · exact h
      · exfalso
        exact hp_fix x (σ.injective (h.trans hσpx.symm)).symm
    intro y
    rcases hcases y with rfl | rfl
    · exact hσx
    · exact hσpx
  have horb : ∀ y : α, orbitFinset σ y = {y} := by
    intro y; ext z
    rw [mem_orbitFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact Function.IsFixedPt.iterate (hσ_id y) n
    · rintro rfl; exact ⟨0, rfl⟩
  have hnum : numCycles σ = 2 := by
    unfold numCycles
    have : Finset.univ.image (orbitFinset σ) = Finset.univ.image (fun y : α => ({y} : Finset α)) :=
      Finset.image_congr fun y _ => horb y
    rw [this, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, hcard]
  have hsub : Subsingleton (RibbonGroup p σ) := by
    have hgen1 : ∀ y : α, (PresentedGroup.of y : RibbonGroup p σ) = 1 := by
      intro y
      have hcw := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inr ⟨y, rfl⟩)
      have hmp : Function.minimalPeriod σ y = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (hσ_id y)
      have hcw_eq : cycleWord σ y = FreeGroup.of y := by
        unfold cycleWord
        rw [hmp]
        simp
      rw [hcw_eq] at hcw
      exact hcw
    have hmk1 : ∀ w : FreeGroup α, PresentedGroup.mk (ribbonRels p σ) w = 1 := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => exact map_one _
      | of y => exact hgen1 y
      | inv_of y => rw [map_inv]; exact (congrArg Inv.inv (hgen1 y)).trans inv_one
      | mul w1 w2 ih1 ih2 => rw [map_mul, ih1, ih2, mul_one]
    constructor
    intro a b
    induction a using QuotientGroup.induction_on with | H w1 =>
    induction b using QuotientGroup.induction_on with | H w2 =>
    exact (hmk1 w1).trans (hmk1 w2).symm
  haveI : Subsingleton (RibbonGroup p σ) := hsub
  haveI : Subsingleton (surfaceGroup 0) := surfaceGroup_zero_subsingleton'
  exact ⟨hnum, ⟨{
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => by simp }⟩⟩

lemma isSingleCycle_of_numCycles_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h : numCycles σ = 1) : IsSingleCycle σ := by
  intro x y
  have h1 : (Finset.univ.image (orbitFinset σ)).card = 1 := h
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp h1
  have hx : orbitFinset σ x = S := by
    have : orbitFinset σ x ∈ ({S} : Finset (Finset α)) := hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact Finset.mem_singleton.mp this
  have hy : orbitFinset σ y = S := by
    have : orbitFinset σ y ∈ ({S} : Finset (Finset α)) := hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)
    exact Finset.mem_singleton.mp this
  have : y ∈ orbitFinset σ x := by rw [hx, ← hy]; exact self_mem_orbitFinset σ y
  exact mem_orbitFinset.mp this

lemma ribbon_single_cycle_to_surface {α : Type*} [Fintype α] [DecidableEq α]
    (p σ : Equiv.Perm α) (hp_inv : ∀ x, p (p x) = x) (hp_fix : ∀ x, p x ≠ x)
    (hsingle : IsSingleCycle (p.trans σ)) (hV : numCycles σ = 1) :
    ∃ g : ℕ, 2 * g + 1 = Fintype.card α / 2 + 1 ∧
      Nonempty (RibbonGroup p σ ≃* surfaceGroup g) := by
  classical
  have hσ_single : IsSingleCycle σ := isSingleCycle_of_numCycles_eq_one σ hV
  have hne : Nonempty α := by
    have hcard_pos : 0 < (Finset.univ.image (orbitFinset σ)).card := by
      have h1 : (Finset.univ.image (orbitFinset σ)).card = 1 := hV
      omega
    obtain ⟨_, hmem⟩ := Finset.card_pos.mp hcard_pos
    rcases Finset.mem_image.mp hmem with ⟨x₀, _, _⟩
    exact ⟨x₀⟩
  obtain ⟨x₀⟩ := hne
  let eFin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ι := { x : α // eFin x < eFin (p x) }
  let eLit : α ≃ ι × Bool :=
    { toFun := fun x =>
        if h : eFin x < eFin (p x) then (⟨x, h⟩, false)
        else (⟨p x, by
          rw [hp_inv]
          have hne_fin : eFin x ≠ eFin (p x) := fun heq => hp_fix x (eFin.injective heq).symm
          exact lt_of_le_of_ne (le_of_not_gt h) hne_fin.symm⟩, true)
      invFun := fun z => if z.2 then p z.1.1 else z.1.1
      left_inv := fun x => by
        by_cases h : eFin x < eFin (p x)
        · simp [h]
        · simp [h, hp_inv]
      right_inv := fun z => by
        rcases z with ⟨⟨x, hx⟩, s⟩
        cases s with
        | false => simp [hx]
        | true =>
          have hnot : ¬ eFin (p x) < eFin x := not_lt.mpr (le_of_lt hx)
          simp [hp_inv, hnot] }
  have heLit_p : ∀ x : α, eLit (p x) = flipLit (eLit x) := by
    intro x
    by_cases h : eFin x < eFin (p x)
    · have hnot : ¬ eFin (p x) < eFin x := not_lt.mpr (le_of_lt h)
      simp [eLit, flipLit, hp_inv, h, hnot]
    · have hlt : eFin (p x) < eFin (p (p x)) := by
        rw [hp_inv]
        have hne_fin : eFin x ≠ eFin (p x) := fun heq => hp_fix x (eFin.injective heq).symm
        exact lt_of_le_of_ne (le_of_not_gt h) hne_fin.symm
      simp [eLit, flipLit, h, hlt]
  have hcard_lit : Fintype.card α = 2 * Fintype.card ι := by
    have h1 := Fintype.card_congr eLit
    simp only [Fintype.card_prod, Fintype.card_bool] at h1
    omega
  have hmp_x0 : Function.minimalPeriod σ x₀ = Fintype.card α := by
    rw [minimalPeriod_eq_card_orbitFinset]
    have : orbitFinset σ x₀ = Finset.univ := by
      ext y; simp only [mem_orbitFinset, Finset.mem_univ, iff_true]
      exact hσ_single x₀ y
    rw [this, Finset.card_univ]
  have hpos_card : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let W : List (ι × Bool) := List.ofFn fun i : Fin (Fintype.card α) => eLit (σ^[i.1] x₀)
  have hW_len : W.length = Fintype.card α := by simp [W]
  have hnd : W.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [W, List.getElem_ofFn] at hij
    have heq := eLit.injective hij
    have hi : i.1 < Function.minimalPeriod σ x₀ := by rw [hmp_x0]; simpa [W] using i.2
    have hj : j.1 < Function.minimalPeriod σ x₀ := by rw [hmp_x0]; simpa [W] using j.2
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi hj heq)
  have hmem : ∀ z : ι × Bool, z ∈ W := by
    intro z
    obtain ⟨n, hn⟩ := hσ_single x₀ (eLit.symm z)
    have hper : Function.IsPeriodicPt σ (Fintype.card α) x₀ := by
      rw [← hmp_x0]; exact Function.isPeriodicPt_minimalPeriod (⇑σ) x₀
    have hmod : σ^[n % Fintype.card α] x₀ = σ^[n] x₀ := by
      have hdiv : n = n % Fintype.card α + (n / Fintype.card α) * Fintype.card α := by
        have := Nat.div_add_mod n (Fintype.card α); ring_nf at this ⊢; omega
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / Fintype.card α)]
    have hlt : n % Fintype.card α < W.length := by rw [hW_len]; exact Nat.mod_lt n hpos_card
    have hget : W[n % Fintype.card α]'hlt = z := by
      simp only [W, List.getElem_ofFn, hmod, hn, eLit.apply_symm_apply]
    rw [← hget]
    exact List.getElem_mem hlt
  have hnext : ∀ x : α, listNext W hnd hmem (eLit x) = eLit (σ x) := by
    intro x
    obtain ⟨n, hn⟩ := hσ_single x₀ x
    have hper : Function.IsPeriodicPt σ (Fintype.card α) x₀ := by
      rw [← hmp_x0]; exact Function.isPeriodicPt_minimalPeriod (⇑σ) x₀
    set r := n % Fintype.card α
    have hr_lt : r < W.length := by rw [hW_len]; exact Nat.mod_lt n hpos_card
    have hx_eq : σ^[r] x₀ = x := by
      have hdiv : n = r + (n / Fintype.card α) * Fintype.card α := by
        have := Nat.div_add_mod n (Fintype.card α); ring_nf at this ⊢; omega
      rw [← hn]
      conv_rhs => rw [hdiv, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
      rw [Function.IsFixedPt.iterate hper (n / Fintype.card α)]
    have hget_r : W[r]'hr_lt = eLit x := by simp [W, hx_eq]
    rw [← hget_r, listNext_getElem W hnd hmem r hr_lt]
    simp only [W, List.getElem_ofFn, List.length_ofFn]
    have hmod_step : σ^[(r + 1) % Fintype.card α] x₀ = σ (σ^[r] x₀) := by
      by_cases hlast : r + 1 = Fintype.card α
      · rw [hlast, Nat.mod_self, Function.iterate_zero_apply]
        have hsucc : r.succ = Fintype.card α := hlast
        conv_rhs => rw [← Function.iterate_succ_apply' σ r x₀, hsucc]
        exact hper.symm
      · have hlt1 : r + 1 < Fintype.card α := by omega
        rw [Nat.mod_eq_of_lt hlt1, Function.iterate_succ_apply']
    rw [hmod_step, hx_eq]
  have hwc_conj : ∀ x : α, wordCorner W hnd hmem (eLit x) = eLit ((p.trans σ) x) := by
    intro x
    change listNext W hnd hmem (flipLit (eLit x)) = eLit (σ (p x))
    rw [← heLit_p x, hnext (p x)]
  have hwc_single : IsSingleCycle (wordCorner W hnd hmem) := by
    have hiter : ∀ m x, (wordCorner W hnd hmem)^[m] (eLit x) = eLit ((p.trans σ)^[m] x) := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hwc_conj]
    intro z1 z2
    obtain ⟨m, hm⟩ := hsingle (eLit.symm z1) (eLit.symm z2)
    refine ⟨m, ?_⟩
    have := hiter m (eLit.symm z1)
    rw [eLit.apply_symm_apply, hm, eLit.apply_symm_apply] at this
    exact this
  obtain ⟨heven_ι, Φ, t, hΦ⟩ := brahana_normalize (Fintype.card ι) rfl W hnd hmem hwc_single
  let g := Fintype.card ι / 2
  have hg_arith : 2 * g + 1 = Fintype.card α / 2 + 1 := by
    rcases heven_ι with ⟨k, hk⟩
    omega
  -- Now construct `RibbonGroup p σ ≃* PresentedGroup surfRels` (= `surfaceGroup g`)
  let surfRels : Set (FreeGroup (Fin g × Bool)) := {surfaceRelator g}
  let liftα : FreeGroup α →* FreeGroup ι := FreeGroup.lift (fun x => evalLit (eLit x))
  have hliftα_cw0 : liftα (cycleWord σ x₀) = evalWord W := by
    unfold cycleWord evalWord
    rw [map_list_prod, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [W, hmp_x0]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Function.comp_def, List.getElem_map, W, liftα]
      simp
  let toSurf_gen : α → PresentedGroup surfRels := fun x =>
    PresentedGroup.mk surfRels (Φ (evalLit (eLit x)))
  have htoSurf_lift : ∀ w : FreeGroup α,
      FreeGroup.lift toSurf_gen w = PresentedGroup.mk surfRels (Φ (liftα w)) := by
    have hcomp : FreeGroup.lift toSurf_gen =
        (PresentedGroup.mk surfRels).comp (Φ.toMonoidHom.comp liftα) := by
      apply FreeGroup.ext_hom; intro x
      simp [toSurf_gen, liftα]
    exact fun w => DFunLike.congr_fun hcomp w
  have htoSurf_rels : ∀ r ∈ ribbonRels p σ, FreeGroup.lift toSurf_gen r = 1 := by
    intro r hr
    rcases hr with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [htoSurf_lift, map_mul, map_mul, map_mul]
      have h1 : liftα (FreeGroup.of k) = evalLit (eLit k) := by simp [liftα]
      have h2 : liftα (FreeGroup.of (p k)) = evalLit (flipLit (eLit k)) := by
        simp [liftα, heLit_p k]
      rw [h1, h2, ← map_mul, ← map_mul]
      have hmul : evalLit (eLit k) * evalLit (flipLit (eLit k)) = 1 := by
        rcases eLit k with ⟨i, s⟩; cases s <;> simp [evalLit, flipLit]
      rw [hmul, map_one, map_one]
    · obtain ⟨n, hn⟩ := hσ_single x₀ k
      rw [← hn]
      have hconj_cw : PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ (σ^[n] x₀)))) = 1 := by
        have hrel1 : PresentedGroup.mk surfRels (surfaceRelator g) = 1 :=
          PresentedGroup.one_of_mem (Set.mem_singleton _)
        have hbase : PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ x₀))) = 1 := by
          rw [hliftα_cw0, hΦ, map_mul, map_mul, map_inv, hrel1]
          group
        have hstep_cw : ∀ y : α,
            PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ y))) = 1 →
            PresentedGroup.mk surfRels (Φ (liftα (cycleWord σ (σ y)))) = 1 := by
          intro y hy
          have hm1 : Function.minimalPeriod σ y = Function.minimalPeriod σ (σ y) :=
            (minimalPeriod_apply σ y).symm
          have hpos_m : 0 < Function.minimalPeriod σ y :=
            Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ y)
          have hcw_rel : cycleWord σ (σ y) = (FreeGroup.of y)⁻¹ * cycleWord σ y * FreeGroup.of y := by
            set m := Function.minimalPeriod σ y with hm_def
            let tail : List (FreeGroup α) :=
              List.ofFn fun i : Fin (m - 1) => FreeGroup.of (σ^[i.1 + 1] y)
            have h1 : cycleWord σ y = FreeGroup.of y * tail.prod := by
              unfold cycleWord
              have hl : (List.ofFn fun i : Fin m => FreeGroup.of (σ^[i.1] y)) =
                  FreeGroup.of y :: tail := by
                apply List.ext_getElem
                · simp [tail]; omega
                · intro i h1 h2
                  cases i with
                  | zero => simp
                  | succ i => simp [tail]
              rw [hl, List.prod_cons]
            have h2 : cycleWord σ (σ y) = tail.prod * FreeGroup.of y := by
              unfold cycleWord
              have hl : (List.ofFn fun i : Fin (Function.minimalPeriod σ (σ y)) =>
                  FreeGroup.of (σ^[i.1] (σ y))) = tail ++ [FreeGroup.of y] := by
                apply List.ext_getElem
                · simp [tail, ← hm1]; omega
                · intro i h1 h2
                  rw [List.getElem_ofFn]
                  by_cases hlt : i < m - 1
                  · rw [List.getElem_append_left (by simp [tail]; exact hlt)]
                    simp [tail, Function.iterate_succ_apply]
                  · have hi : i = m - 1 := by simp [tail] at h2; omega
                    rw [List.getElem_append_right (by simp [tail]; omega)]
                    have hsub0 : i - tail.length = 0 := by simp [tail]; omega
                    simp only [hsub0, List.getElem_singleton]
                    rw [← Function.iterate_succ_apply σ i y]
                    have him : i.succ = Function.minimalPeriod σ y := by omega
                    rw [him]
                    exact congrArg FreeGroup.of (Function.isPeriodicPt_minimalPeriod (⇑σ) y)
              rw [hl, List.prod_append, List.prod_singleton]
            rw [h1, h2]; group
          simp only [hcw_rel, map_mul, map_inv, hy]
          group
        clear hn
        induction n with
        | zero => exact hbase
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hstep_cw _ ih
      rw [htoSurf_lift]
      exact hconj_cw
  let toSurf : RibbonGroup p σ →* PresentedGroup surfRels := PresentedGroup.toGroup htoSurf_rels
  let liftι : FreeGroup ι →* RibbonGroup p σ := FreeGroup.lift (fun i => PresentedGroup.of i.1)
  have hliftι_lit : ∀ x : α, liftι (evalLit (eLit x)) = PresentedGroup.of x := by
    intro x
    dsimp [eLit]
    split_ifs with h
    · simp [evalLit, liftι]
    · simp only [evalLit, ite_true, map_inv, liftι]
      change (PresentedGroup.of (p x) : RibbonGroup p σ)⁻¹ = PresentedGroup.of x
      have hpair : (PresentedGroup.of (p x) : RibbonGroup p σ) * PresentedGroup.of x = 1 := by
        have hrel := PresentedGroup.one_of_mem (rels := ribbonRels p σ) (Or.inl ⟨p x, rfl⟩)
        rw [hp_inv, map_mul] at hrel; exact hrel
      exact inv_eq_of_mul_eq_one_right hpair
  have hliftι_liftα : ∀ w : FreeGroup α, liftι (liftα w) = PresentedGroup.mk (ribbonRels p σ) w := by
    have hcomp : liftι.comp liftα = PresentedGroup.mk (ribbonRels p σ) := by
      apply FreeGroup.ext_hom; intro x
      simp only [MonoidHom.comp_apply]
      have h1 : liftα (FreeGroup.of x) = evalLit (eLit x) := by simp [liftα]
      rw [h1]
      exact hliftι_lit x
    exact fun w => DFunLike.congr_fun hcomp w
  let fromSurf_gen : Fin g × Bool → RibbonGroup p σ := fun j =>
    liftι (Φ.symm (FreeGroup.of j))
  have hfromSurf_lift : ∀ w : FreeGroup (Fin g × Bool),
      FreeGroup.lift fromSurf_gen w = liftι (Φ.symm w) := by
    have hcomp : FreeGroup.lift fromSurf_gen = liftι.comp Φ.symm.toMonoidHom := by
      apply FreeGroup.ext_hom; intro j
      simp [fromSurf_gen]
    exact fun w => DFunLike.congr_fun hcomp w
  have hfromSurf_rels : ∀ r ∈ surfRels, FreeGroup.lift fromSurf_gen r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, hfromSurf_lift]
    have hrel_pre : surfaceRelator g = t⁻¹ * Φ (evalWord W) * t := by
      dsimp only [g]; rw [hΦ]; group
    have hcw1 : PresentedGroup.mk (ribbonRels p σ) (cycleWord σ x₀) = 1 :=
      PresentedGroup.one_of_mem (Or.inr ⟨x₀, rfl⟩)
    simp only [hrel_pre, map_mul, map_inv, Φ.symm_apply_apply, ← hliftα_cw0, hliftι_liftα, hcw1]
    group
  let fromSurf : PresentedGroup surfRels →* RibbonGroup p σ := PresentedGroup.toGroup hfromSurf_rels
  have hfromSurf_mk : ∀ w : FreeGroup (Fin g × Bool),
      fromSurf (PresentedGroup.mk surfRels w) = liftι (Φ.symm w) := by
    intro w
    change FreeGroup.lift fromSurf_gen w = liftι (Φ.symm w)
    exact hfromSurf_lift w
  have hlr : ∀ u : RibbonGroup p σ, fromSurf (toSurf u) = u := by
    have hcomp : fromSurf.comp toSurf = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : toSurf (PresentedGroup.of x) = PresentedGroup.mk surfRels (Φ (evalLit (eLit x))) :=
        PresentedGroup.toGroup.of htoSurf_rels
      rw [h1, hfromSurf_mk, Φ.symm_apply_apply, hliftι_lit]
    exact fun u => DFunLike.congr_fun hcomp u
  have hrl : ∀ u : PresentedGroup surfRels, toSurf (fromSurf u) = u := by
    have hcomp : toSurf.comp fromSurf = MonoidHom.id _ := by
      apply PresentedGroup.ext; intro j
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : fromSurf (PresentedGroup.of j) = liftι (Φ.symm (FreeGroup.of j)) :=
        PresentedGroup.toGroup.of hfromSurf_rels
      rw [h1]
      have hto_ι : ∀ w : FreeGroup ι, toSurf (liftι w) = PresentedGroup.mk surfRels (Φ w) := by
        have hc : toSurf.comp liftι = (PresentedGroup.mk surfRels).comp Φ.toMonoidHom := by
          apply FreeGroup.ext_hom; intro i
          simp only [MonoidHom.comp_apply]
          have hi1 : liftι (FreeGroup.of i) = PresentedGroup.of i.1 := by simp [liftι]
          rw [hi1]
          have hi2 : toSurf (PresentedGroup.of i.1) = PresentedGroup.mk surfRels (Φ (evalLit (eLit i.1))) :=
            PresentedGroup.toGroup.of htoSurf_rels
          rw [hi2]
          have he : eLit i.1 = (i, false) := by simp [eLit, i.2]
          rw [he]; rfl
        exact fun w => DFunLike.congr_fun hc w
      rw [hto_ι, Φ.apply_symm_apply]; rfl
    exact fun u => DFunLike.congr_fun hcomp u
  have hiso : RibbonGroup p σ ≃* PresentedGroup surfRels :=
    { toFun := toSurf, invFun := fromSurf, left_inv := hlr, right_inv := hrl,
      map_mul' := fun a b => toSurf.map_mul a b }
  exact ⟨g, hg_arith, ⟨hiso⟩⟩

theorem ribbon_to_surface :
    ∀ (v : ℕ) {α : Type} [Fintype α] [DecidableEq α]
      (p σ : Equiv.Perm α),
      numCycles σ = v →
      1 ≤ v →
      (∀ x, p (p x) = x) →
      (∀ x, p x ≠ x) →
      IsSingleCycle (p.trans σ) →
      ∃ g : ℕ, 2 * g + v = Fintype.card α / 2 + 1 ∧
        Nonempty (RibbonGroup p σ ≃* surfaceGroup g) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro α _ _ p σ hv hv1 hp_inv hp_fix hsingle
    by_cases hv_eq1 : v = 1
    · subst hv_eq1
      exact ribbon_single_cycle_to_surface p σ hp_inv hp_fix hsingle hv
    · have hv2 : 2 ≤ numCycles σ := by omega
      have hev := even_card_of_fpf_involution p hp_inv hp_fix
      have hcard_pos : 0 < Fintype.card α := by
        by_contra h0
        have h0' : Fintype.card α = 0 := by omega
        haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h0'
        have : numCycles σ = 0 := by simp [numCycles]
        omega
      by_cases hcard2 : Fintype.card α = 2
      · obtain ⟨hnum2, hiso⟩ := ribbon_card_two p σ hp_inv hp_fix hsingle hcard2
        refine ⟨0, by omega, hiso⟩
      · have hcard4 : 4 ≤ Fintype.card α := by
          rcases hev with ⟨k, hk⟩
          omega
        obtain ⟨α', _, _, p', σ', hcard', hnum', hp'_inv, hp'_fix, hsingle', ⟨e1⟩⟩ :=
          ribbon_merge_step p σ hp_inv hp_fix hsingle hv2 hcard4
        obtain ⟨g, hgarith, ⟨e2⟩⟩ :=
          ih (numCycles σ') (by omega) p' σ' rfl (by omega) hp'_inv hp'_fix hsingle'
        refine ⟨g, ?_, ⟨e1.trans e2⟩⟩
        rcases hev with ⟨k, hk⟩
        omega

theorem combinatorial_even_genus :
    ∀ (E : ℕ) (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))),
      (∀ k, p (p k) = k) →
      (∀ k, p k ≠ k) →
      (∀ k, p (antipode hE k) = antipode hE (p k)) →
      HasOneAntipodalFixed hE p →
      ∃ g : ℕ, Even g ∧ Nonempty (SidePairingGroup hE p ≃* surfaceGroup g) := by
  intro E hE p hp_inv hp_fix hp_anti hone
  have hsingle : IsSingleCycle (p.trans (cornerPerm hE p)) := by
    have heq : p.trans (cornerPerm hE p) = nextSide hE := by
      ext k; simp [cornerPerm, hp_inv]
    rw [heq]
    exact nextSide_isSingleCycle hE
  have hV_pos : 1 ≤ numCycles (cornerPerm hE p) := by
    have hmem : orbitFinset (cornerPerm hE p) ⟨0, by omega⟩ ∈
        Finset.univ.image (orbitFinset (cornerPerm hE p)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  obtain ⟨g, hgarith, hiso⟩ :=
    ribbon_to_surface (numCycles (cornerPerm hE p)) p (cornerPerm hE p) rfl hV_pos hp_inv hp_fix hsingle
  rw [Fintype.card_fin] at hgarith
  have hdiv4 := antipodal_parity_dvd_four hE p hp_inv hp_fix hp_anti hone
  have h2g : (2 : ℤ) * (g : ℤ) = (E : ℤ) + 1 - (numCycles (cornerPerm hE p) : ℤ) := by omega
  rw [← h2g] at hdiv4
  rcases hdiv4 with ⟨m, hm⟩
  have hgeven : Even g := ⟨m.toNat, by omega⟩
  exact ⟨g, hgeven, hiso⟩

end FinalGlue


end OMA.P_mo_442186_c2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_442186_c2_R1_H2_R1.H1 :=
  OMA.P_mo_442186_c2_R1_H2_R1_H1.combinatorial_even_genus
