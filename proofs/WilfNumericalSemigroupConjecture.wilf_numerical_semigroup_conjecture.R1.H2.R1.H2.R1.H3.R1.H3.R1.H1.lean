import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1
namespace WilfKunzTail

open scoped BigOperators
open Classical

/-
Section 1: Genuine Numerical Semigroups, Invariants, and Minimal Generators

A numerical semigroup is an additive submonoid `S : AddSubmonoid ℕ` whose complement in `ℕ`
is finite. We formalize its conductor `c(S)`, left element count `n(S) = |S ∩ [0, c(S))|`,
multiplicity `m(S)`, unique minimal generating set `minGens S`, and embedding dimension `e(S)`.
-/

/-- A numerical semigroup is a cofinite additive submonoid of `ℕ`. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (Set.univ \ (S : Set ℕ)).Finite

theorem isNumericalSemigroup_iff_eventually_mem (S : AddSubmonoid ℕ) :
    IsNumericalSemigroup S ↔ ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ∈ S := by
  constructor
  · intro hS
    refine ⟨hS.toFinset.sup id + 1, ?_⟩
    intro x hx
    by_contra hxS
    have hmem : x ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨Set.mem_univ x, hxS⟩
    have hle : x ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨K, hK⟩
    refine (Set.finite_lt_nat K).subset ?_
    intro x hx
    have hxnot : x ∉ S := hx.2
    change x < K
    by_contra hge
    exact hxnot (hK x (Nat.le_of_not_lt hge))

/-- The conductor `c(S)`: the least `c : ℕ` such that every `x ≥ c` belongs to `S`. -/
noncomputable def conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find ((isNumericalSemigroup_iff_eventually_mem S).mp hS)

theorem mem_of_conductor_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx : conductor S hS ≤ x) : x ∈ S :=
  Nat.find_spec ((isNumericalSemigroup_iff_eventually_mem S).mp hS) x hx

theorem conductor_le_of_forall_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {K : ℕ} (hK : ∀ x : ℕ, K ≤ x → x ∈ S) : conductor S hS ≤ K :=
  Nat.find_min' ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hK

theorem conductor_sub_one_not_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : conductor S hS - 1 ∉ S := by
  intro hmem
  have hlt : conductor S hS - 1 < conductor S hS := Nat.sub_lt hc Nat.one_pos
  have hnot := Nat.find_min ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hlt
  apply hnot
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · exact hmem
  · exact mem_of_conductor_le S hS (by omega)

theorem conductor_eq_zero_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    conductor S hS = 0 ↔ ∀ x : ℕ, x ∈ S := by
  constructor
  · intro hc x
    exact mem_of_conductor_le S hS (by omega)
  · intro hall
    have hle : conductor S hS ≤ 0 := conductor_le_of_forall_mem S hS (fun x _ => hall x)
    omega

/-- The finite set of left (sporadic) elements `S ∩ [0, c(S))`. -/
noncomputable def leftElements (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS)).filter (· ∈ S)

/-- `n(S) = |S ∩ [0, c(S))|`, the number of elements of `S` strictly below the conductor. -/
noncomputable def leftCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (leftElements S hS).card

theorem leftCount_le_conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    leftCount S hS ≤ conductor S hS := by
  unfold leftCount leftElements
  calc ((Finset.range (conductor S hS)).filter (· ∈ S)).card
      ≤ (Finset.range (conductor S hS)).card := Finset.card_filter_le _ _
    _ = conductor S hS := Finset.card_range _

theorem leftCount_pos_of_conductor_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : 0 < leftCount S hS := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  simp [leftElements, hc, S.zero_mem]

theorem exists_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ x : ℕ, 0 < x ∧ x ∈ S :=
  ⟨max 1 (conductor S hS), by positivity, mem_of_conductor_le S hS (le_max_right _ _)⟩

/-- The multiplicity `m(S)`: the least positive element of `S`. -/
noncomputable def multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find (exists_pos_mem S hS)

theorem multiplicity_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    0 < multiplicity S hS :=
  (Nat.find_spec (exists_pos_mem S hS)).1

theorem multiplicity_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ S :=
  (Nat.find_spec (exists_pos_mem S hS)).2

theorem multiplicity_le_of_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx0 : 0 < x) (hxS : x ∈ S) : multiplicity S hS ≤ x :=
  Nat.find_min' (exists_pos_mem S hS) ⟨hx0, hxS⟩

theorem multiplicity_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    multiplicity S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro hm
    rw [conductor_eq_zero_iff]
    intro x
    have h1 : 1 ∈ S := hm ▸ multiplicity_mem S hS
    simpa using S.nsmul_mem h1 x
  · intro hc
    have h1 : 1 ∈ S := ((conductor_eq_zero_iff S hS).mp hc) 1
    have hle : multiplicity S hS ≤ 1 := multiplicity_le_of_pos_mem S hS Nat.one_pos h1
    have hpos : 0 < multiplicity S hS := multiplicity_pos S hS
    omega

theorem conductor_ge_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : multiplicity S hS ≤ conductor S hS :=
  multiplicity_le_of_pos_mem S hS hc (mem_of_conductor_le S hS (le_refl _))

/-- Multiples of `m(S)` below `c(S)` always force `c(S) ≤ m(S) * n(S)`. -/
theorem conductor_le_multiplicity_mul_leftCount (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    conductor S hS ≤ multiplicity S hS * leftCount S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · simp [hc0]
  · let q := (c - 1) / m
    let img := (Finset.range (q + 1)).image (fun k => k * m)
    have hsub : img ⊆ leftElements S hS := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkm : k * m ≤ c - 1 := by
        calc k * m ≤ q * m := Nat.mul_le_mul_right m hkle
          _ = ((c - 1) / m) * m := rfl
          _ ≤ c - 1 := Nat.div_mul_le_self (c - 1) m
      have hlt : k * m < c := Nat.lt_of_le_of_lt hkm (Nat.sub_lt hcpos Nat.one_pos)
      have hmem : k * m ∈ S := by
        simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩
    have hinj : Set.InjOn (fun k : ℕ => k * m) (Finset.range (q + 1)) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
    have hcard : q + 1 ≤ leftCount S hS := by
      calc q + 1 = (Finset.range (q + 1)).card := (Finset.card_range _).symm
        _ = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (leftElements S hS).card := Finset.card_le_card hsub
        _ = leftCount S hS := rfl
    have hdiv : c - 1 < m * (q + 1) := by
      have h1 : m * q + (c - 1) % m = c - 1 := Nat.div_add_mod (c - 1) m
      have h2 : (c - 1) % m < m := Nat.mod_lt (c - 1) hm
      linarith
    have hcle : c ≤ m * (q + 1) := by omega
    exact le_trans hcle (Nat.mul_le_mul_left m hcard)

/-- An irreducible (minimal) positive generator of `S`: a positive element of `S` not
expressible as a sum of two positive elements of `S`. -/
def IsMinimalGen (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∈ S ∧ ∀ a b : ℕ, a ∈ S → b ∈ S → 0 < a → 0 < b → x ≠ a + b

theorem isMinimalGen_lt_bound (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {x : ℕ} (hx : IsMinimalGen S x) :
    x < conductor S hS + multiplicity S hS + 1 := by
  by_contra hge
  have hm_pos : 0 < multiplicity S hS := multiplicity_pos S hS
  have hm_mem : multiplicity S hS ∈ S := multiplicity_mem S hS
  have hdiff_ge : conductor S hS ≤ x - multiplicity S hS := by omega
  have hdiff_pos : 0 < x - multiplicity S hS := by omega
  have hdiff_mem : x - multiplicity S hS ∈ S := mem_of_conductor_le S hS hdiff_ge
  exact hx.2.2 (x - multiplicity S hS) (multiplicity S hS) hdiff_mem hm_mem hdiff_pos hm_pos
    (by omega)

/-- The unique finite minimal generating set of a numerical semigroup `S`. -/
noncomputable def minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS + multiplicity S hS + 1)).filter (IsMinimalGen S)

theorem mem_minGens_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {x : ℕ} :
    x ∈ minGens S hS ↔ IsMinimalGen S x := by
  unfold minGens
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨isMinimalGen_lt_bound S hS h, h⟩⟩

/-- The minimal generators generate `S` as an `AddSubmonoid ℕ`. -/
theorem closure_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    AddSubmonoid.closure (minGens S hS : Set ℕ) = S := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    intro x hx
    have hx' : x ∈ minGens S hS := hx
    exact ((mem_minGens_iff S hS).mp hx').2.1
  · intro x hxS
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact (AddSubmonoid.closure _).zero_mem
      · by_cases hmin : IsMinimalGen S x
        · exact AddSubmonoid.subset_closure ((mem_minGens_iff S hS).mpr hmin)
        · unfold IsMinimalGen at hmin
          push Not at hmin
          rcases hmin hxpos hxS with ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
          rw [hsum]
          exact (AddSubmonoid.closure _).add_mem (ih a (by omega) haS) (ih b (by omega) hbS)

/-- Uniqueness/minimality: every generating set `G` of `S` contains `minGens S hS`. -/
theorem minGens_subset_of_closure_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {G : Set ℕ} (hG : AddSubmonoid.closure G = S) :
    (minGens S hS : Set ℕ) ⊆ G := by
  intro x hx
  have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
  have hx0pos : 0 < x := hxmin.1
  have hxcl : x ∈ AddSubmonoid.closure G := hG.symm ▸ hxmin.2.1
  have hprop : ∀ y ∈ AddSubmonoid.closure G, y = 0 ∨ y ∈ G ∨
      ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ y = a + b := by
    intro y hy
    refine AddSubmonoid.closure_induction
      (fun g hg => Or.inr (Or.inl hg))
      (Or.inl rfl)
      (fun u v hu hv ihu ihv => ?_) hy
    have huS : u ∈ S := hG ▸ hu
    have hvS : v ∈ S := hG ▸ hv
    rcases Nat.eq_zero_or_pos u with rfl | hupos
    · simpa using ihv
    · rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · simpa using ihu
      · exact Or.inr (Or.inr ⟨u, v, huS, hvS, hupos, hvpos, rfl⟩)
  rcases hprop x hxcl with hx0 | hxG | ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
  · omega
  · exact hxG
  · exact False.elim (hxmin.2.2 a b haS hbS hapos hbpos hsum)

theorem multiplicity_mem_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ minGens S hS := by
  rw [mem_minGens_iff]
  refine ⟨multiplicity_pos S hS, multiplicity_mem S hS, ?_⟩
  intro a b haS hbS hapos hbpos hsum
  have ha := multiplicity_le_of_pos_mem S hS hapos haS
  have hb := multiplicity_le_of_pos_mem S hS hbpos hbS
  omega

/-- Embedding dimension `e(S) = |minGens S|`, the cardinality of the unique minimal
generating set of `S`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (minGens S hS).card

theorem one_le_embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    1 ≤ embeddingDim S hS :=
  Finset.card_pos.mpr ⟨multiplicity S hS, multiplicity_mem_minGens S hS⟩

/-- Distinct minimal generators of `S` live in distinct residue classes modulo `m(S)`. -/
theorem minGens_mod_multiplicity_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    Set.InjOn (fun g => g % multiplicity S hS) (minGens S hS : Set ℕ) := by
  have haux : ∀ {x y : ℕ}, x ∈ minGens S hS → y ∈ minGens S hS →
      x % multiplicity S hS = y % multiplicity S hS → x < y → False := by
    intro x y hx hy hmod hlt
    have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
    have hymin : IsMinimalGen S y := (mem_minGens_iff S hS).mp hy
    set m := multiplicity S hS
    have hmpos : 0 < m := multiplicity_pos S hS
    have hmmem : m ∈ S := multiplicity_mem S hS
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqy : m * (y / m) + y % m = y := Nat.div_add_mod y m
    have hqlt : x / m < y / m := by
      by_contra hge
      have h1 : m * (y / m) ≤ m * (x / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
      omega
    let k := y / m - x / m
    have hkpos : 0 < k := by omega
    have hy_eq : y = x + m * k := by
      have : m * k = m * (y / m) - m * (x / m) := Nat.mul_sub_left_distrib m (y / m) (x / m)
      have hle : m * (x / m) ≤ m * (y / m) := Nat.mul_le_mul_left m (Nat.le_of_lt hqlt)
      omega
    have hkm_pos : 0 < m * k := Nat.mul_pos hmpos hkpos
    have hkm_mem : m * k ∈ S := by
      simpa [smul_eq_mul, mul_comm] using S.nsmul_mem hmmem k
    exact hymin.2.2 x (m * k) hxmin.2.1 hkm_mem hxmin.1 hkm_pos hy_eq
  intro x hx y hy hmod
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (haux hx hy hmod hlt)
  · rfl
  · exact False.elim (haux hy hx hmod.symm hgt)

theorem embeddingDim_le_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    embeddingDim S hS ≤ multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  have hsub : (minGens S hS).image (fun g => g % m) ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt g hm)
  calc embeddingDim S hS
      = (minGens S hS).card := rfl
    _ = ((minGens S hS).image (fun g => g % m)).card :=
        (Finset.card_image_of_injOn (minGens_mod_multiplicity_injOn S hS)).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem embeddingDim_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    embeddingDim S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro he
    have hm_mem : multiplicity S hS ∈ minGens S hS := multiplicity_mem_minGens S hS
    have hsing : minGens S hS = {multiplicity S hS} := by
      rcases Finset.card_eq_one.mp he with ⟨a, ha⟩
      rw [ha] at hm_mem ⊢
      simp only [Finset.mem_singleton] at hm_mem
      rw [hm_mem]
    have hcl : AddSubmonoid.closure ({multiplicity S hS} : Set ℕ) = S := by
      simpa [hsing] using closure_minGens S hS
    set m := multiplicity S hS
    by_contra hcne
    have hcpos : 0 < conductor S hS := Nat.pos_of_ne_zero hcne
    have hmgt1 : 1 < m := by
      have := multiplicity_pos S hS
      have hne1 : m ≠ 1 := fun h1 =>
        hcne ((multiplicity_eq_one_iff_conductor_eq_zero S hS).mp h1)
      omega
    have hmem : m * conductor S hS + 1 ∈ S :=
      mem_of_conductor_le S hS (by nlinarith)
    have hdiv_all : ∀ y ∈ AddSubmonoid.closure ({m} : Set ℕ), m ∣ y := by
      intro y hy
      refine AddSubmonoid.closure_induction
        (fun g hg => by simp only [Set.mem_singleton_iff] at hg; rw [hg])
        (Nat.dvd_zero m)
        (fun u v _ _ hu hv => Nat.dvd_add hu hv) hy
    have hdvd : m ∣ (m * conductor S hS + 1) := hdiv_all _ (hcl.symm ▸ hmem)
    have hdvd1 : m ∣ 1 := (Nat.dvd_add_right ⟨conductor S hS, rfl⟩).mp hdvd
    have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  · intro hc
    have hm1 : multiplicity S hS = 1 :=
      (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc
    have h1 := one_le_embeddingDim S hS
    have h2 := embeddingDim_le_multiplicity S hS
    omega

theorem wilf_of_multiplicity_eq_embeddingDim (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (hme : multiplicity S hS = embeddingDim S hS) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  rw [← hme]
  exact conductor_le_multiplicity_mul_leftCount S hS

/-- Standard interval semigroup `⟨m, m+1, ..., m+e-1⟩` witnessing embedding dimension `e`
and multiplicity `m` whenever `2 ≤ e ≤ m`. -/
def intervalSemigroup (m e : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Finset.Ico m (m + e) : Set ℕ)

theorem intervalSemigroup_isNumerical (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    IsNumericalSemigroup (intervalSemigroup m e) := by
  rw [isNumericalSemigroup_iff_eventually_mem]
  refine ⟨m * m, fun x hx => ?_⟩
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hm1_mem : m + 1 ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  let r := x % m
  have hrlt : r < m := Nat.mod_lt x hmpos
  have hrle : r * (m + 1) ≤ x := by
    have : r ≤ m - 1 := by omega
    have h1 : r * (m + 1) ≤ (m - 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) this
    have h2 : (m - 1) * (m + 1) ≤ m * m := by
      rcases m with _ | m'
      · omega
      · simp only [Nat.add_sub_cancel]
        nlinarith
    omega
  have hdvd : m ∣ (x - r * (m + 1)) := by
    have hmod : x = m * (x / m) + r := (Nat.div_add_mod x m).symm
    have hq : r ≤ x / m := by
      by_contra hlt
      have h1 : x / m + 1 ≤ r := by omega
      have h2 : x < m * (x / m + 1) := by
        have : m * (x / m + 1) = m * (x / m) + m := by ring
        omega
      have h3 : m * (x / m + 1) ≤ m * r := Nat.mul_le_mul_left m h1
      have h4 : m * r ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
      have h5 : m * (m - 1) < m * m := by
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      omega
    refine ⟨x / m - r, ?_⟩
    have : m * (x / m - r) + r * (m + 1) = m * (x / m) + r := by
      rw [Nat.mul_sub_left_distrib]
      have hrm : m * r ≤ m * (x / m) := Nat.mul_le_mul_left m hq
      have : r * (m + 1) = m * r + r := by ring
      omega
    omega
  rcases hdvd with ⟨k, hk⟩
  have hx_eq : x = k * m + r * (m + 1) := by
    have : m * k = k * m := mul_comm m k
    omega
  rw [hx_eq]
  exact (intervalSemigroup m e).add_mem
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm_mem k)
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm1_mem r)

theorem intervalSemigroup_structure (m e : ℕ) (_he : 2 ≤ e) (_hme : e ≤ m) :
    ∀ x ∈ intervalSemigroup m e,
      x = 0 ∨ (m ≤ x ∧ (x < 2 * m → x ∈ Finset.Ico m (m + e))) := by
  intro x hx
  refine AddSubmonoid.closure_induction
    (fun g hg => ?_)
    (Or.inl rfl)
    (fun u v _ _ ihu ihv => ?_) hx
  · have hg' : g ∈ Finset.Ico m (m + e) := hg
    exact Or.inr ⟨(Finset.mem_Ico.mp hg').1, fun _ => hg'⟩
  · rcases ihu with rfl | ⟨hum, hu2⟩
    · simpa using ihv
    · rcases ihv with rfl | ⟨hvm, _⟩
      · rw [add_zero]; exact Or.inr ⟨hum, hu2⟩
      · exact Or.inr ⟨by omega, fun hlt => by omega⟩

theorem intervalSemigroup_multiplicity_and_embeddingDim (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    let hS := intervalSemigroup_isNumerical m e he hme
    multiplicity (intervalSemigroup m e) hS = m ∧
    embeddingDim (intervalSemigroup m e) hS = e := by
  intro hS
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hmult : multiplicity (intervalSemigroup m e) hS = m := by
    apply le_antisymm
    · exact multiplicity_le_of_pos_mem _ hS hmpos hm_mem
    · have hmp := multiplicity_pos _ hS
      have hmm := multiplicity_mem _ hS
      rcases intervalSemigroup_structure m e he hme _ hmm with h0 | ⟨hle, _⟩
      · omega
      · exact hle
  have hgens : minGens (intervalSemigroup m e) hS = Finset.Ico m (m + e) := by
    apply Finset.ext
    intro g
    rw [mem_minGens_iff]
    constructor
    · intro hgmin
      have hsub := minGens_subset_of_closure_eq (intervalSemigroup m e) hS
        (G := (Finset.Ico m (m + e) : Set ℕ)) rfl
      exact hsub ((mem_minGens_iff _ hS).mpr hgmin)
    · intro hgIco
      have hbounds := Finset.mem_Ico.mp hgIco
      refine ⟨by omega, AddSubmonoid.subset_closure hgIco, ?_⟩
      intro a b haS hbS hapos hbpos hsum
      rcases intervalSemigroup_structure m e he hme a haS with rfl | ⟨ham, _⟩
      · omega
      · rcases intervalSemigroup_structure m e he hme b hbS with rfl | ⟨hbm, _⟩
        · omega
        · omega
  exact ⟨hmult, by simp [embeddingDim, hgens]⟩

/-
Section 2: Apéry Representatives, Genus Formula, Dimension 2, and Fiber Involution
-/

theorem exists_mem_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    ∃ x : ℕ, x ∈ S ∧ x % multiplicity S hS = r % multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  refine ⟨m * conductor S hS + r % m, ?_, ?_⟩
  · apply mem_of_conductor_le S hS
    have : 1 * conductor S hS ≤ m * conductor S hS :=
      Nat.mul_le_mul_right (conductor S hS) hm
    omega
  · rw [Nat.mul_add_mod, Nat.mod_mod]

/-- The Apéry representative `a_r` of `S` in residue class `r mod m(S)`:
the least element of `S` congruent to `r` modulo `m(S)`. -/
noncomputable def apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) : ℕ :=
  Nat.find (exists_mem_mod_eq S hS r)

theorem apery_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r ∈ S :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).1

theorem apery_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r % multiplicity S hS = r % multiplicity S hS :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).2

theorem apery_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r % multiplicity S hS = r := by
  rw [apery_mod_eq, Nat.mod_eq_of_lt hr]

theorem apery_le_of_mem_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r x : ℕ}
    (hx : x ∈ S) (hmod : x % multiplicity S hS = r % multiplicity S hS) :
    apery S hS r ≤ x :=
  Nat.find_min' (exists_mem_mod_eq S hS r) ⟨hx, hmod⟩

theorem apery_zero (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    apery S hS 0 = 0 := by
  have hle := apery_le_of_mem_mod S hS (r := 0) (x := 0) S.zero_mem rfl
  omega

theorem mem_iff_apery_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (x : ℕ) :
    x ∈ S ↔ apery S hS (x % multiplicity S hS) ≤ x := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  constructor
  · intro hx
    exact apery_le_of_mem_mod S hS hx (Nat.mod_mod x m).symm
  · intro hle
    set a := apery S hS (x % m)
    have hamod : a % m = x % m := apery_mod S hS (Nat.mod_lt x hm)
    have hqa : m * (a / m) + a % m = a := Nat.div_add_mod a m
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqle : a / m ≤ x / m := by
      by_contra hgt
      have : x / m + 1 ≤ a / m := by omega
      have h1 : m * (x / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
      have h2 : m * (x / m + 1) = m * (x / m) + m := by ring
      omega
    let k := x / m - a / m
    have hx_eq : x = a + k * m := by
      have : m * k = m * (x / m) - m * (a / m) := Nat.mul_sub_left_distrib m (x / m) (a / m)
      have hmul_le : m * (a / m) ≤ m * (x / m) := Nat.mul_le_mul_left m hqle
      have hcomm : m * k = k * m := mul_comm m k
      omega
    rw [hx_eq]
    exact S.add_mem (apery_mem S hS (x % m))
      (by simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k)

/-- `β(S) = max_{0 ≤ r < m(S)} a_r`, the largest Apéry representative of `S`. -/
noncomputable def maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (Finset.range (multiplicity S hS)).sup (apery S hS)

theorem apery_le_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r ≤ maxApery S hS :=
  Finset.le_sup (f := apery S hS) (Finset.mem_range.mpr hr)

theorem exists_apery_eq_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ r < multiplicity S hS, apery S hS r = maxApery S hS := by
  have hne : (Finset.range (multiplicity S hS)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (multiplicity_pos S hS)⟩
  have hsup : maxApery S hS = (Finset.range (multiplicity S hS)).sup' hne (apery S hS) := by
    unfold maxApery
    exact (Finset.sup'_eq_sup hne (apery S hS)).symm
  rcases Finset.exists_mem_eq_sup' hne (apery S hS) with ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_range.mp hr, by rw [hsup, heq]⟩

/-- When `c(S) > 0`, the largest Apéry representative satisfies `β = c + m - 1`. -/
theorem maxApery_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) :
    maxApery S hS = conductor S hS + multiplicity S hS - 1 := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  apply le_antisymm
  · unfold maxApery
    apply Finset.sup_le
    intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    by_contra hgt
    have hge : c + m ≤ apery S hS r := by omega
    have hsub_ge : c ≤ apery S hS r - m := by omega
    have hsub_mem : apery S hS r - m ∈ S := mem_of_conductor_le S hS hsub_ge
    have hsub_mod : (apery S hS r - m) % m = r % m := by
      have ha_eq : apery S hS r = (apery S hS r - m) + m := by omega
      have h1 : apery S hS r % m = ((apery S hS r - m) + m) % m := by rw [← ha_eq]
      rw [Nat.add_mod_right] at h1
      rw [← h1, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
    have hmin := apery_le_of_mem_mod S hS hsub_mem hsub_mod
    omega
  · let r0 := (c - 1) % m
    have hr0 : r0 < m := Nat.mod_lt (c - 1) hm
    have hnot : c - 1 ∉ S := conductor_sub_one_not_mem S hS hc
    have hgt : c - 1 < apery S hS r0 := by
      by_contra hle
      exact hnot ((mem_iff_apery_le S hS (c - 1)).mpr (Nat.le_of_not_lt hle))
    have hamod : apery S hS r0 % m = r0 := apery_mod S hS hr0
    have hqa : m * (apery S hS r0 / m) + r0 = apery S hS r0 := by
      simpa [hamod] using Nat.div_add_mod (apery S hS r0) m
    have hqc : m * ((c - 1) / m) + r0 = c - 1 := Nat.div_add_mod (c - 1) m
    have hqgt : (c - 1) / m < apery S hS r0 / m := by
      by_contra hqle
      have : m * (apery S hS r0 / m) ≤ m * ((c - 1) / m) :=
        Nat.mul_le_mul_left m (Nat.le_of_not_lt hqle)
      omega
    have hge : c + m - 1 ≤ apery S hS r0 := by
      have : (c - 1) / m + 1 ≤ apery S hS r0 / m := hqgt
      have hmul : m * ((c - 1) / m + 1) ≤ m * (apery S hS r0 / m) :=
        Nat.mul_le_mul_left m this
      have hexp : m * ((c - 1) / m + 1) = m * ((c - 1) / m) + m := by ring
      omega
    exact le_trans hge (apery_le_maxApery S hS hr0)

/-- Exact Selmer–Apéry genus identity:
`2 * ∑_{r=0}^{m-1} a_r = 2 * m * (c - n) + m * (m - 1)`. -/
theorem two_mul_sum_apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    2 * ∑ r ∈ Finset.range (multiplicity S hS), apery S hS r =
      2 * multiplicity S hS * (conductor S hS - leftCount S hS) +
        multiplicity S hS * (multiplicity S hS - 1) := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hm : 0 < m := multiplicity_pos S hS
  let gaps := (Finset.range c).filter (· ∉ S)
  have hgaps_card : gaps.card = c - n := by
    have hpart : ((Finset.range c).filter (· ∈ S)).card +
        ((Finset.range c).filter (· ∉ S)).card = (Finset.range c).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.range c) (p := (· ∈ S))
    rw [Finset.card_range] at hpart
    have hn_eq : ((Finset.range c).filter (· ∈ S)).card = n := rfl
    have hg_eq : ((Finset.range c).filter (· ∉ S)).card = gaps.card := rfl
    omega
  let sig := (Finset.range m).sigma (fun r => Finset.range (apery S hS r / m))
  have hbij : sig.card = gaps.card := by
    refine Finset.card_bij (fun p _ => m * p.2 + p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hj⟩
      have hrlt : p.1 < m := Finset.mem_range.mp hr
      have hjlt : p.2 < apery S hS p.1 / m := Finset.mem_range.mp hj
      have hmod : (m * p.2 + p.1) % m = p.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
      have hamod : apery S hS p.1 % m = p.1 := apery_mod S hS hrlt
      have haeq : m * (apery S hS p.1 / m) + p.1 = apery S hS p.1 := by
        simpa [hamod] using Nat.div_add_mod (apery S hS p.1) m
      have hlt_a : m * p.2 + p.1 < apery S hS p.1 := by
        have h1 : p.2 + 1 ≤ apery S hS p.1 / m := hjlt
        have h2 : m * (p.2 + 1) ≤ m * (apery S hS p.1 / m) := Nat.mul_le_mul_left m h1
        have h3 : m * (p.2 + 1) = m * p.2 + m := by ring
        omega
      have hnotS : m * p.2 + p.1 ∉ S := by
        intro hmem
        have := (mem_iff_apery_le S hS (m * p.2 + p.1)).mp hmem
        rw [hmod] at this
        omega
      have hlt_c : m * p.2 + p.1 < c := by
        by_contra hgec
        exact hnotS (mem_of_conductor_le S hS (Nat.le_of_not_lt hgec))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_c, hnotS⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨hr1, _⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hr2, _⟩
      have hr1lt : p1.1 < m := Finset.mem_range.mp hr1
      have hr2lt : p2.1 < m := Finset.mem_range.mp hr2
      have hfst : p1.1 = p2.1 := by
        have h1 : (m * p1.2 + p1.1) % m = p1.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1lt]
        have h2 : (m * p2.2 + p2.1) % m = p2.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2lt]
        rw [← h1, heq, h2]
      have hsnd : p1.2 = p2.2 := by
        rw [hfst] at heq
        have : m * p1.2 = m * p2.2 := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_left hm this
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff] at hfst hsnd ⊢
      exact ⟨hfst, hsnd.recOn (by rfl)⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hxnot⟩
      let r := x % m
      let j := x / m
      have hrlt : r < m := Nat.mod_lt x hm
      have hxeq : m * j + r = x := Nat.div_add_mod x m
      have hxlt_a : x < apery S hS r := by
        by_contra hge
        exact hxnot ((mem_iff_apery_le S hS x).mpr (Nat.le_of_not_lt hge))
      have hamod : apery S hS r % m = r := apery_mod S hS hrlt
      have haeq : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have hjlt : j < apery S hS r / m := by
        by_contra hjge
        have : m * (apery S hS r / m) ≤ m * j :=
          Nat.mul_le_mul_left m (Nat.le_of_not_lt hjge)
        omega
      refine ⟨⟨r, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hrlt, Finset.mem_range.mpr hjlt⟩,
        hxeq⟩
  have hsig_card : sig.card = ∑ r ∈ Finset.range m, (apery S hS r / m) := by
    simp [sig, Finset.card_sigma, Finset.card_range]
  have hsum_q : ∑ r ∈ Finset.range m, (apery S hS r / m) = c - n := by
    rw [← hsig_card, hbij, hgaps_card]
  have hsum_a : ∑ r ∈ Finset.range m, apery S hS r =
      m * (c - n) + ∑ r ∈ Finset.range m, r := by
    calc ∑ r ∈ Finset.range m, apery S hS r
        = ∑ r ∈ Finset.range m, (m * (apery S hS r / m) + r) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            have hrlt : r < m := Finset.mem_range.mp hr
            have hamod : apery S hS r % m = r := apery_mod S hS hrlt
            simpa [hamod] using (Nat.div_add_mod (apery S hS r) m).symm
      _ = (∑ r ∈ Finset.range m, m * (apery S hS r / m)) + ∑ r ∈ Finset.range m, r :=
            Finset.sum_add_distrib
      _ = m * (∑ r ∈ Finset.range m, (apery S hS r / m)) + ∑ r ∈ Finset.range m, r := by
            rw [← Finset.mul_sum]
      _ = m * (c - n) + ∑ r ∈ Finset.range m, r := by rw [hsum_q]
  have hrange : (∑ r ∈ Finset.range m, r) * 2 = m * (m - 1) :=
    Finset.sum_range_id_mul_two m
  calc 2 * ∑ r ∈ Finset.range m, apery S hS r
      = 2 * (m * (c - n)) + 2 * ∑ r ∈ Finset.range m, r := by
          rw [hsum_a, Nat.mul_add]
    _ = 2 * m * (c - n) + (∑ r ∈ Finset.range m, r) * 2 := by ring
    _ = 2 * m * (c - n) + m * (m - 1) := by rw [hrange]

/-- Sylvester's theorem for embedding dimension `e = 2`: `2 * n(S) = c(S)` identically. -/
theorem two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he : embeddingDim S hS = 2) :
    2 * leftCount S hS = conductor S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hcpos : 0 < c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hmpos : 0 < m := multiplicity_pos S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have herase_card : ((minGens S hS).erase m).card = 1 := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = 1
    omega
  rcases Finset.card_eq_one.mp herase_card with ⟨g, hg_eq⟩
  have hg_in_erase : g ∈ (minGens S hS).erase m := by rw [hg_eq]; simp
  have hg_ne_m : g ≠ m := (Finset.mem_erase.mp hg_in_erase).1
  have hg_in_min : g ∈ minGens S hS := (Finset.mem_erase.mp hg_in_erase).2
  have hg_min : IsMinimalGen S g := (mem_minGens_iff S hS).mp hg_in_min
  have hmltg : m < g := by
    have := multiplicity_le_of_pos_mem S hS hg_min.1 hg_min.2.1
    omega
  have hpair : minGens S hS = {m, g} := by
    ext x
    constructor
    · intro hx
      by_cases hxm : x = m
      · simp [hxm]
      · have : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        rw [hg_eq] at this
        simp only [Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm_mem
      · exact hg_in_min
  have hcl : AddSubmonoid.closure ({m, g} : Set ℕ) = S := by
    simpa [hpair] using closure_minGens S hS
  have hrep : ∀ x ∈ S, ∃ u v : ℕ, x = u * m + v * g := by
    intro x hx
    have hx' : x ∈ AddSubmonoid.closure ({m, g} : Set ℕ) := hcl.symm ▸ hx
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp⟩
      (fun a b _ _ iha ihb => ?_) hx'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rcases iha with ⟨u1, v1, rfl⟩
      rcases ihb with ⟨u2, v2, rfl⟩
      exact ⟨u1 + u2, v1 + v2, by ring⟩
  have hcop : Nat.Coprime m g := by
    set p := Nat.gcd m g
    have hp_m : p ∣ m := Nat.gcd_dvd_left m g
    have hp_g : p ∣ g := Nat.gcd_dvd_right m g
    have hp_all : ∀ x ∈ S, p ∣ x := by
      intro x hx
      rcases hrep x hx with ⟨u, v, rfl⟩
      exact Nat.dvd_add (dvd_mul_of_dvd_right hp_m u) (dvd_mul_of_dvd_right hp_g v)
    have hpc : p ∣ c := hp_all c (mem_of_conductor_le S hS (le_refl c))
    have hpc1 : p ∣ (c + 1) := hp_all (c + 1) (mem_of_conductor_le S hS (by omega))
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpc).mp hpc1
    exact Nat.dvd_one.mp hp1
  have hapery_kg : ∀ k < m, apery S hS ((k * g) % m) = k * g := by
    intro k hk
    have hkg_mem : k * g ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hg_min.2.1 k
    have hle : apery S hS ((k * g) % m) ≤ k * g :=
      apery_le_of_mem_mod S hS hkg_mem (Nat.mod_mod (k * g) m).symm
    set a := apery S hS ((k * g) % m)
    rcases hrep a (apery_mem S hS ((k * g) % m)) with ⟨u, v, ha_eq⟩
    by_cases hvk : k ≤ v
    · have : k * g ≤ v * g := Nat.mul_le_mul_right g hvk
      omega
    · have hvlt : v < k := by omega
      have hamod : a % m = (k * g) % m := apery_mod S hS (Nat.mod_lt (k * g) hmpos)
      have hdiv_diff : m ∣ (k * g - a) := by
        have h1 : m * (a / m) + a % m = a := Nat.div_add_mod a m
        have h2 : m * ((k * g) / m) + (k * g) % m = k * g := Nat.div_add_mod (k * g) m
        refine ⟨(k * g) / m - a / m, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hqle : a / m ≤ (k * g) / m := by
          by_contra hqgt
          have : (k * g) / m + 1 ≤ a / m := by omega
          have hmul : m * ((k * g) / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
          have hexp : m * ((k * g) / m + 1) = m * ((k * g) / m) + m := by ring
          omega
        have : m * (a / m) ≤ m * ((k * g) / m) := Nat.mul_le_mul_left m hqle
        omega
      have hkv_eq : (k - v) * g = (k * g - a) + u * m := by
        rw [Nat.sub_mul]
        have hvg : v * g ≤ a := by omega
        omega
      have hdvd_kvg : m ∣ (k - v) * g := by
        rw [hkv_eq]
        exact Nat.dvd_add hdiv_diff ⟨u, mul_comm u m⟩
      have hdvd_kv : m ∣ (k - v) := hcop.dvd_of_dvd_mul_right hdvd_kvg
      have hkv_pos : 0 < k - v := by omega
      have hle_kv : m ≤ k - v := Nat.le_of_dvd hkv_pos hdvd_kv
      omega
  have hinj : Set.InjOn (fun k : ℕ => (k * g) % m) (Finset.range m) := by
    intro k1 hk1 k2 hk2 hmod
    dsimp only at hmod
    have hk1' : k1 < m := Finset.mem_range.mp hk1
    have hk2' : k2 < m := Finset.mem_range.mp hk2
    have heq_a : k1 * g = k2 * g := by
      rw [← hapery_kg k1 hk1', hmod, hapery_kg k2 hk2']
    exact Nat.eq_of_mul_eq_mul_right hg_min.1 heq_a
  have himg : (Finset.range m).image (fun k => (k * g) % m) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt (k * g) hmpos)
    · rw [Finset.card_image_of_injOn hinj]
  have hmax : maxApery S hS = (m - 1) * g := by
    apply le_antisymm
    · unfold maxApery
      rw [← himg, Finset.sup_image]
      apply Finset.sup_le
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      change apery S hS ((k * g) % m) ≤ (m - 1) * g
      rw [hapery_kg k hklt]
      exact Nat.mul_le_mul_right g (by omega)
    · have hm1 : m - 1 < m := Nat.sub_lt hmpos Nat.one_pos
      have hle := apery_le_maxApery S hS (Nat.mod_lt ((m - 1) * g) hmpos)
      rw [hapery_kg (m - 1) hm1] at hle
      exact hle
  have hbeta : c + m - 1 = (m - 1) * g := by
    rw [← maxApery_eq S hS hcpos, hmax]
  have hsum : 2 * ∑ r ∈ Finset.range m, apery S hS r = g * (m * (m - 1)) := by
    rw [← himg, Finset.sum_image hinj]
    have hcongr : ∑ k ∈ Finset.range m, apery S hS ((k * g) % m) =
        ∑ k ∈ Finset.range m, g * k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hapery_kg k (Finset.mem_range.mp hk), mul_comm]
    rw [hcongr, ← Finset.mul_sum]
    have hrange : (∑ k ∈ Finset.range m, k) * 2 = m * (m - 1) :=
      Finset.sum_range_id_mul_two m
    calc 2 * (g * ∑ k ∈ Finset.range m, k)
        = g * ((∑ k ∈ Finset.range m, k) * 2) := by ring
      _ = g * (m * (m - 1)) := by rw [hrange]
  have hgenus := two_mul_sum_apery S hS
  have h_eq : 2 * m * (c - n) + m * (m - 1) = g * (m * (m - 1)) := by
    calc 2 * m * (c - n) + m * (m - 1)
        = 2 * ∑ r ∈ Finset.range m, apery S hS r := hgenus.symm
      _ = g * (m * (m - 1)) := hsum
  have h_div : 2 * (c - n) + (m - 1) = g * (m - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hmpos
    nlinarith
  have h_cn : n ≤ c := leftCount_le_conductor S hS
  have h_gm : g * (m - 1) = (m - 1) * g := mul_comm g (m - 1)
  omega

/-
Downsets in `ℕ^d`, Fiber-Reflection Involution, Lex-First Apéry Downset, and Eqs. (1)–(2)
-/

/-- A finite subset `B ⊆ ℕ^d` is a downset (order ideal) if it contains `0` and is closed
downward under coordinatewise inequality. -/
def IsDownset {d : ℕ} (B : Finset (Fin d → ℕ)) : Prop :=
  (0 : Fin d → ℕ) ∈ B ∧ ∀ x ∈ B, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ B

/-- The `i`-th standard coordinate unit vector `e_i ∈ ℕ^d`. -/
def unitVec {d : ℕ} (i : Fin d) : Fin d → ℕ :=
  Function.update 0 i 1

@[simp]
theorem unitVec_self {d : ℕ} (i : Fin d) : unitVec i i = 1 := by
  simp [unitVec]

theorem unitVec_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, h]

/-- Integer linear weight `w(x) = ∑_i g_i x_i`. -/
def weightN {d : ℕ} (g : Fin d → ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, g i * x i

/-- Real linear weight `w(x) = ∑_i g_i x_i`. -/
def weightR {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) : ℝ :=
  ∑ i : Fin d, g i * (x i : ℝ)

theorem weightR_zero {d : ℕ} (g : Fin d → ℝ) : weightR g 0 = 0 := by
  simp [weightR]

theorem weightR_unitVec {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    weightR g (unitVec i) = g i := by
  unfold weightR
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hj; simp [unitVec_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem weightR_update {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    weightR g (Function.update x i t) = weightR g x - g i * (x i : ℝ) + g i * (t : ℝ) := by
  unfold weightR
  have h1 : ∑ j : Fin d, g j * ((Function.update x i t j : ℕ) : ℝ) =
      g i * (t : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ j : Fin d, g j * (x j : ℝ) =
      g i * (x i : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- Length `L_i(x)` of the `i`-fiber `{0, ..., L_i(x)}` through `x` in `B`. -/
def fiberLen {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : ℕ :=
  ((Finset.range (B.sup (fun z => z i) + 2)).filter (fun t => Function.update x i t ∈ B)).sup id

theorem fiberLen_update {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d)
    (x : Fin d → ℕ) (s : ℕ) :
    fiberLen B i (Function.update x i s) = fiberLen B i x := by
  unfold fiberLen
  simp only [Function.update_idem]

theorem update_mem_iff_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) (t : ℕ) :
    Function.update x i t ∈ B ↔ t ≤ fiberLen B i x := by
  let S := (Finset.range (B.sup (fun z => z i) + 2)).filter (fun s => Function.update x i s ∈ B)
  have h0B : Function.update x i 0 ∈ B := by
    refine hB.2 x hx _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0B⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hmax_mem : S.sup id ∈ S := by
    rw [← Finset.sup'_eq_sup hne id]
    rcases Finset.exists_mem_eq_sup' hne id with ⟨s, hs, heq⟩
    rw [heq]
    exact hs
  have hL_mem : Function.update x i (fiberLen B i x) ∈ B :=
    (Finset.mem_filter.mp hmax_mem).2
  constructor
  · intro htB
    have ht_le : t ≤ B.sup (fun z => z i) := by
      have := Finset.le_sup (f := fun z : Fin d → ℕ => z i) htB
      simpa using this
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htB⟩
    exact Finset.le_sup (f := id) htS
  · intro htle
    refine hB.2 (Function.update x i (fiberLen B i x)) hL_mem _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simpa using htle
    · simp [hji]

theorem coord_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : x i ≤ fiberLen B i x := by
  rw [← update_mem_iff_le_fiberLen hB i hx (x i), Function.update_eq_self]
  exact hx

theorem update_fiberLen_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    Function.update x i (fiberLen B i x) ∈ B :=
  (update_mem_iff_le_fiberLen hB i hx (fiberLen B i x)).mpr (le_refl _)

/-- Fiber-reflection involution `σ_i(x) = update x i (L_i(x) - x_i)` on a downset `B`. -/
def fiberReflect {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : Fin d → ℕ :=
  Function.update x i (fiberLen B i x - x i)

theorem fiberReflect_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : fiberReflect B i x ∈ B := by
  unfold fiberReflect
  rw [update_mem_iff_le_fiberLen hB i hx]
  omega

theorem fiberReflect_involutive {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    fiberReflect B i (fiberReflect B i x) = x := by
  have hle : x i ≤ fiberLen B i x := coord_le_fiberLen hB i hx
  unfold fiberReflect
  rw [fiberLen_update, Function.update_self, Function.update_idem]
  have hsub : fiberLen B i x - (fiberLen B i x - x i) = x i := by omega
  rw [hsub, Function.update_eq_self]

/-- Conditional symmetry along `i`-fibers: `2 * ∑_{x ∈ B} x_i = ∑_{x ∈ B} L_i(x)`. -/
theorem two_mul_sum_coord_eq_sum_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)}
    (hB : IsDownset B) (i : Fin d) :
    2 * ∑ x ∈ B, x i = ∑ x ∈ B, fiberLen B i x := by
  have hbij : ∑ x ∈ B, x i = ∑ x ∈ B, (fiberLen B i x - x i) := by
    refine Finset.sum_bij (fun x _ => fiberReflect B i x) ?_ ?_ ?_ ?_
    · intro x hx; exact fiberReflect_mem hB i hx
    · intro x1 hx1 x2 hx2 heq
      rw [← fiberReflect_involutive hB i hx1, heq, fiberReflect_involutive hB i hx2]
    · intro y hy
      exact ⟨fiberReflect B i y, fiberReflect_mem hB i hy, fiberReflect_involutive hB i hy⟩
    · intro x hx
      have hle := coord_le_fiberLen hB i hx
      unfold fiberReflect
      rw [fiberLen_update, Function.update_self]
      omega
  have hadd : (∑ x ∈ B, x i) + ∑ x ∈ B, (fiberLen B i x - x i) =
      ∑ x ∈ B, fiberLen B i x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hle := coord_le_fiberLen hB i hx
    omega
  omega

/-- Unnormalized endpoint slack `H(B, g, β) = ∑_i ∑_{x ∈ B} (β - w(update x i L_i(x)))`. -/
def unnormDefectR {d : ℕ} (B : Finset (Fin d → ℕ)) (g : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))

/-- Equation (1) in unnormalized form (valid for all positive/arbitrary real weights):
`∑_{x ∈ B} (β - w(update x i L_i(x))) = |B|*β - ∑_{x ∈ B} w(x) - g_i * ∑_{x ∈ B} x_i`
and `H = d * |B| * β - (d + 1) * ∑_{x ∈ B} w(x)`. -/
theorem sum_fiber_slack_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) (i : Fin d) :
    ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by
  have hfib : (∑ x ∈ B, (fiberLen B i x : ℝ)) = 2 * ∑ x ∈ B, (x i : ℝ) := by
    exact_mod_cast (two_mul_sum_coord_eq_sum_fiberLen hB i).symm
  have hupd : ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) =
      (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
    calc ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x))
        = ∑ x ∈ B, (weightR g x - g i * (x i : ℝ) + g i * (fiberLen B i x : ℝ)) := by
            refine Finset.sum_congr rfl (fun x _ => weightR_update g x i (fiberLen B i x))
      _ = (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) +
            g i * (∑ x ∈ B, (fiberLen B i x : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
            rw [hfib]; ring
  calc ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))
      = (∑ _x ∈ B, β) - ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) := by
          rw [Finset.sum_sub_distrib]
    _ = (B.card : ℝ) * β - ((∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hupd]
    _ = (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by ring

theorem unnormDefectR_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) :
    unnormDefectR B g β =
      (d : ℝ) * (B.card : ℝ) * β - ((d : ℝ) + 1) * ∑ x ∈ B, weightR g x := by
  unfold unnormDefectR
  have h1 : ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      ∑ i : Fin d, ((B.card : ℝ) * β - (∑ x ∈ B, weightR g x) -
        g i * (∑ x ∈ B, (x i : ℝ))) :=
    Finset.sum_congr rfl (fun i _ => sum_fiber_slack_eq hB g β i)
  have h2 : ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ)) = ∑ x ∈ B, weightR g x := by
    calc ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ))
        = ∑ i : Fin d, ∑ x ∈ B, g i * (x i : ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ x ∈ B, ∑ i : Fin d, g i * (x i : ℝ) := Finset.sum_comm
      _ = ∑ x ∈ B, weightR g x := rfl
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2]
  ring

/-- Strict lexicographic order on `Fin d → ℕ`. -/
def lexLt {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  ∃ i : Fin d, x i < y i ∧ ∀ j : Fin d, j < i → x j = y j

theorem lexLt_irrefl {d : ℕ} (x : Fin d → ℕ) : ¬ lexLt x x := by
  rintro ⟨i, hlt, _⟩
  exact Nat.lt_irrefl _ hlt

theorem lexLt_trans {d : ℕ} {x y z : Fin d → ℕ}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  rcases hxy with ⟨i1, h1, heq1⟩
  rcases hyz with ⟨i2, h2, heq2⟩
  rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
  · refine ⟨i1, ?_, fun j hj => (heq1 j hj).trans (heq2 j (lt_trans hj hlt))⟩
    rw [← heq2 i1 hlt]; exact h1
  · exact ⟨i1, lt_trans h1 h2, fun j hj => (heq1 j hj).trans (heq2 j hj)⟩
  · refine ⟨i2, ?_, fun j hj => (heq1 j (lt_trans hj hgt)).trans (heq2 j hj)⟩
    rw [heq1 i2 hgt]; exact h2

theorem lexLt_trichotomy {d : ℕ} (x y : Fin d → ℕ) :
    lexLt x y ∨ x = y ∨ lexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hdiff_ex : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    let D := Finset.univ.filter (fun i : Fin d => x i ≠ y i)
    have hDne : D.Nonempty := by
      rcases hdiff_ex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := D.min' hDne
    have hi0_mem : i0 ∈ D := Finset.min'_mem D hDne
    have hi0_ne : x i0 ≠ y i0 := (Finset.mem_filter.mp hi0_mem).2
    have hprev : ∀ j : Fin d, j < i0 → x j = y j := by
      intro j hj
      by_contra hjne
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact not_le_of_gt hj (Finset.min'_le D j hjD)
    rcases lt_or_gt_of_ne hi0_ne with hlt | hgt
    · exact Or.inl ⟨i0, hlt, hprev⟩
    · exact Or.inr (Or.inr ⟨i0, hgt, fun j hj => (hprev j hj).symm⟩)

theorem lexLt_add_right_iff {d : ℕ} (x y u : Fin d → ℕ) :
    lexLt (x + u) (y + u) ↔ lexLt x y := by
  unfold lexLt
  simp only [Pi.add_apply, Nat.add_lt_add_iff_right, add_left_inj]

theorem exists_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ¬ lexLt y x := by
  suffices h : ∀ n : ℕ, ∀ S : Finset (Fin d → ℕ), S.card = n → S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, ¬ lexLt y x from h T.card T rfl hT
  intro n
  induction n with
  | zero =>
    intro S hcard hne
    rcases hne with ⟨x, hx⟩
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ k ih =>
    intro S hcard hne
    rcases hne with ⟨a, ha⟩
    let s := S.erase a
    have hscard : s.card = k := by
      have h1 : s.card = S.card - 1 := Finset.card_erase_of_mem ha
      omega
    by_cases hs : s.Nonempty
    · rcases ih s hscard hs with ⟨m, hm, hmin⟩
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm
      by_cases ham : lexLt a m
      · refine ⟨a, ha, fun y hy hya => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact lexLt_irrefl y hya
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) (lexLt_trans hya ham)
      · refine ⟨m, hmS, fun y hy hym => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact ham hym
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) hym
    · refine ⟨a, ha, fun y hy hya => ?_⟩
      by_cases hya_eq : y = a
      · subst hya_eq; exact lexLt_irrefl y hya
      · exact False.elim (hs ⟨y, Finset.mem_erase.mpr ⟨hya_eq, hy⟩⟩)

noncomputable def lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) : Fin d → ℕ :=
  Classical.choose (exists_lexMin T hT)

theorem lexMin_mem {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    lexMin T hT ∈ T :=
  (Classical.choose_spec (exists_lexMin T hT)).1

theorem not_lexLt_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty)
    {y : Fin d → ℕ} (hy : y ∈ T) : ¬ lexLt y (lexMin T hT) :=
  (Classical.choose_spec (exists_lexMin T hT)).2 y hy

theorem single_le_weightN {d : ℕ} (g x : Fin d → ℕ) (i : Fin d) :
    g i * x i ≤ weightN g x :=
  Finset.single_le_sum (f := fun j => g j * x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Given non-multiplicity minimal generators `g : Fin d → ℕ` of `S` (with `e(S) = d + 1`),
every Apéry representative `a_r` has at least one factorization in `g` alone (using zero
copies of `m(S)`). -/
theorem exists_apery_factorization (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r)).Nonempty := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hrep : ∀ z ∈ S, ∃ (k : ℕ) (x : Fin d → ℕ), z = k * m + weightN g x := by
    intro z hz
    have hz' : z ∈ AddSubmonoid.closure (insert m (Set.range g)) := hg_closure.symm ▸ hz
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp [weightN]⟩
      (fun u v _ _ ihu ihv => ?_) hz'
    · rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, by simp [weightN]⟩
      · refine ⟨0, unitVec i, ?_⟩
        unfold weightN
        rw [Finset.sum_eq_single i]
        · simp [unitVec]
        · intro j _ hj; simp [unitVec_ne hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rcases ihu with ⟨k1, x1, rfl⟩
      rcases ihv with ⟨k2, x2, rfl⟩
      refine ⟨k1 + k2, x1 + x2, ?_⟩
      have hw : weightN g (x1 + x2) = weightN g x1 + weightN g x2 := by
        unfold weightN
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Nat.left_distrib]
      rw [hw]
      ring
  rcases hrep (apery S hS r) (apery_mem S hS r) with ⟨k, x, hax⟩
  have hwx_mem : weightN g x ∈ S := by
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (x i)
  have hwx_mod : weightN g x % m = r % m := by
    have h1 : (k * m + weightN g x) % m = weightN g x % m := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left]
    rw [← h1, ← hax, apery_mod_eq]
  have hle : apery S hS r ≤ weightN g x := apery_le_of_mem_mod S hS hwx_mem hwx_mod
  have hwx_eq : weightN g x = apery S hS r := by omega
  refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hwx_eq⟩⟩
  rw [Finset.mem_range]
  have hxi : g i * x i ≤ weightN g x := single_le_weightN g x i
  have h1le : 1 * x i ≤ g i * x i := Nat.mul_le_mul_right (x i) (hg_pos i)
  omega

/-- Zhai's lexicographically first exponent vector `x^(r) ∈ ℕ^d` representing `a_r`. -/
noncomputable def aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) : Fin d → ℕ :=
  lexMin
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)

/-- Zhai's Apéry factorization downset `B ⊆ ℕ^d` of cardinality `m(S)`. -/
noncomputable def aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) : Finset (Fin d → ℕ) :=
  (Finset.range (multiplicity S hS)).image (aperyLexVec S hS g hg_closure hg_pos)

theorem weightN_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    weightN g (aperyLexVec S hS g hg_closure hg_pos r) = apery S hS r := by
  unfold aperyLexVec
  have hmem := lexMin_mem
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)
  exact (Finset.mem_filter.mp hmem).2

theorem not_lexLt_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) {y : Fin d → ℕ}
    (hy : weightN g y = apery S hS r) :
    ¬ lexLt y (aperyLexVec S hS g hg_closure hg_pos r) := by
  apply not_lexLt_lexMin
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hy⟩
  rw [Finset.mem_range]
  have hxi : g i * y i ≤ weightN g y := single_le_weightN g y i
  have h1le : 1 * y i ≤ g i * y i := Nat.mul_le_mul_right (y i) (hg_pos i)
  omega

theorem aperyLexVec_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (aperyLexVec S hS g hg_closure hg_pos) (Finset.range (multiplicity S hS)) := by
  intro r1 hr1 r2 hr2 heq
  have hr1' : r1 < multiplicity S hS := Finset.mem_range.mp hr1
  have hr2' : r2 < multiplicity S hS := Finset.mem_range.mp hr2
  have hw := congrArg (fun x => weightN g x % multiplicity S hS) heq
  change weightN g (aperyLexVec S hS g hg_closure hg_pos r1) % multiplicity S hS =
    weightN g (aperyLexVec S hS g hg_closure hg_pos r2) % multiplicity S hS at hw
  rw [weightN_aperyLexVec, weightN_aperyLexVec, apery_mod S hS hr1', apery_mod S hS hr2'] at hw
  exact hw

theorem card_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    (aperyDownset S hS g hg_closure hg_pos).card = multiplicity S hS := by
  unfold aperyDownset
  rw [Finset.card_image_of_injOn (aperyLexVec_injOn S hS g hg_closure hg_pos), Finset.card_range]

theorem aperyDownset_residue_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (fun x => weightN g x % multiplicity S hS)
      (aperyDownset S hS g hg_closure hg_pos : Set (Fin d → ℕ)) := by
  intro x1 hx1 x2 hx2 hmod
  rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, rfl⟩
  dsimp only at hmod
  rw [weightN_aperyLexVec, weightN_aperyLexVec,
    apery_mod S hS (Finset.mem_range.mp hr1),
    apery_mod S hS (Finset.mem_range.mp hr2)] at hmod
  rw [hmod]

theorem aperyDownset_isDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    IsDownset (aperyDownset S hS g hg_closure hg_pos) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hw_mem : ∀ z : Fin d → ℕ, weightN g z ∈ S := by
    intro z
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (z i)
  have hw_add : ∀ a b : Fin d → ℕ, weightN g (a + b) = weightN g a + weightN g b := by
    intro a b
    unfold weightN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Nat.left_distrib]
  constructor
  · have h0_eq : aperyLexVec S hS g hg_closure hg_pos 0 = 0 := by
      have hw0 : weightN g (aperyLexVec S hS g hg_closure hg_pos 0) = 0 := by
        rw [weightN_aperyLexVec, apery_zero]
      funext i
      have hxi : g i * aperyLexVec S hS g hg_closure hg_pos 0 i ≤ 0 :=
        (single_le_weightN g (aperyLexVec S hS g hg_closure hg_pos 0) i).trans (le_of_eq hw0)
      have := hg_pos i
      simp only [Pi.zero_apply]
      nlinarith
    rw [← h0_eq]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hmpos, rfl⟩
  · intro x hx y hy_le
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrlt : r < m := Finset.mem_range.mp hr
    let u : Fin d → ℕ := fun i => aperyLexVec S hS g hg_closure hg_pos r i - y i
    have hyu : y + u = aperyLexVec S hS g hg_closure hg_pos r := by
      funext i
      have := hy_le i
      simp only [Pi.add_apply, u]
      omega
    let r' := weightN g y % m
    have hr'lt : r' < m := Nat.mod_lt _ hmpos
    have hwy_ge : apery S hS r' ≤ weightN g y :=
      apery_le_of_mem_mod S hS (hw_mem y) (Nat.mod_mod _ _).symm
    have hwy_eq : weightN g y = apery S hS r' := by
      by_contra hne
      have hwy_gt : apery S hS r' < weightN g y := by omega
      let cand := apery S hS r' + weightN g u
      have hcand_mem : cand ∈ S := S.add_mem (apery_mem S hS r') (hw_mem u)
      have hcand_lt : cand < apery S hS r := by
        have h1 : weightN g (y + u) = apery S hS r := by
          rw [hyu, weightN_aperyLexVec]
        rw [hw_add] at h1
        omega
      have hcand_mod : cand % m = r % m := by
        have h1 : (apery S hS r' + weightN g u) % m = (weightN g y + weightN g u) % m := by
          rw [Nat.add_mod, apery_mod S hS hr'lt, ← Nat.add_mod]
        rw [h1, ← hw_add, hyu, weightN_aperyLexVec, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
      have hmin := apery_le_of_mem_mod S hS hcand_mem hcand_mod
      omega
    let z := aperyLexVec S hS g hg_closure hg_pos r'
    have hy_eq_z : y = z := by
      rcases lexLt_trichotomy y z with hyz | heq | hzy
      · exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r' hwy_eq hyz)
      · exact heq
      · have hzu_lt : lexLt (z + u) (y + u) := (lexLt_add_right_iff z y u).mpr hzy
        rw [hyu] at hzu_lt
        have hw_zu : weightN g (z + u) = apery S hS r := by
          rw [hw_add, weightN_aperyLexVec, ← hwy_eq, ← hw_add, hyu, weightN_aperyLexVec]
        exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r hw_zu hzu_lt)
    rw [hy_eq_z]
    exact Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr hr'lt, rfl⟩

theorem unitVec_mem_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) (i : Fin d) :
    unitVec i ∈ aperyDownset S hS g hg_closure
      (fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_pos : ∀ j : Fin d, 0 < g j :=
    fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
  have hgi_ne_m : g i ≠ m := (Finset.mem_erase.mp (hg_min i)).1
  have hgi_min : IsMinimalGen S (g i) :=
    (mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min i))
  let r := g i % m
  have hrlt : r < m := Nat.mod_lt (g i) hmpos
  have hapery_gi : apery S hS r = g i := by
    have hle : apery S hS r ≤ g i :=
      apery_le_of_mem_mod S hS hgi_min.2.1 (Nat.mod_mod _ _).symm
    by_contra hne
    have hlt : apery S hS r < g i := by omega
    have hamod : apery S hS r % m = r := apery_mod S hS hrlt
    have hdiv : m ∣ (g i - apery S hS r) := by
      have h1 : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have h2 : m * (g i / m) + r = g i := Nat.div_add_mod (g i) m
      have hqle : apery S hS r / m ≤ g i / m := by
        by_contra hqgt
        have : m * (g i / m + 1) ≤ m * (apery S hS r / m) :=
          Nat.mul_le_mul_left m (by omega)
        have : m * (g i / m + 1) = m * (g i / m) + m := by ring
        omega
      refine ⟨g i / m - apery S hS r / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have : m * (apery S hS r / m) ≤ m * (g i / m) := Nat.mul_le_mul_left m hqle
      omega
    rcases hdiv with ⟨k, hk⟩
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · omega
      · exact hkp
    rcases Nat.eq_zero_or_pos (apery S hS r) with ha0 | hapos
    · have hgieq : g i = m * k := by omega
      have hkgt1 : 1 < k := by
        by_cases h1k : k = 1
        · rw [h1k, mul_one] at hgieq; exact False.elim (hgi_ne_m hgieq)
        · omega
      have h1 : m * (k - 1) ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) (k - 1)
      have h2 : 0 < m * (k - 1) := Nat.mul_pos hmpos (by omega)
      have hsum : g i = m * (k - 1) + m := by
        rw [hgieq, Nat.mul_sub_left_distrib, mul_one]
        have : m ≤ m * k := Nat.le_mul_of_pos_right m hkpos
        omega
      exact hgi_min.2.2 (m * (k - 1)) m h1 (multiplicity_mem S hS) h2 hmpos hsum
    · have hmk_mem : m * k ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) k
      exact hgi_min.2.2 (apery S hS r) (m * k) (apery_mem S hS r) hmk_mem
        hapos (Nat.mul_pos hmpos hkpos) (by omega)
  let x := aperyLexVec S hS g hg_closure hg_pos r
  have hwx : weightN g x = g i := by
    rw [weightN_aperyLexVec, hapery_gi]
  have hx_eq : x = unitVec i := by
    rcases Nat.eq_zero_or_pos (x i) with hxi0 | hxipos
    · -- If x i = 0, total weight g i is a sum over j ≠ i
      have hdeg_pos : 0 < ∑ j : Fin d, x j := by
        by_contra hdeg0
        have hdeg0' : ∑ j : Fin d, x j = 0 := by omega
        have hall0 : ∀ j : Fin d, x j = 0 :=
          fun j => Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)).trans (le_of_eq hdeg0'))
        have hw0 : weightN g x = 0 := by
          unfold weightN; simp [hall0]
        have := hg_pos i
        omega
      by_cases hdeg1 : ∑ j : Fin d, x j = 1
      · -- Exactly one j has x j = 1
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        have hxj1 : x j = 1 := by
          have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hother0 : ∀ l : Fin d, l ≠ j → x l = 0 := by
          intro l hlj
          have hpair : x j + x l ≤ ∑ t : Fin d, x t := by
            have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
            have hmeml : l ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
            have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hmeml
            omega
          omega
        have hw_gj : weightN g x = g j := by
          unfold weightN
          rw [Finset.sum_eq_single j]
          · simp [hxj1]
          · intro l _ hlj; simp [hother0 l hlj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        have hji : j = i := hg_inj (hw_gj.symm.trans hwx)
        subst hji
        omega
      · -- Total degree ≥ 2 splits x = y + z with positive weights in S!
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        let y := unitVec j
        let z : Fin d → ℕ := fun l => x l - y l
        have hy_le : ∀ l, y l ≤ x l := by
          intro l
          by_cases hlj : l = j
          · subst hlj; simp only [y, unitVec_self]; omega
          · simp [y, unitVec_ne hlj]
        have hz_pos_deg : 0 < ∑ l : Fin d, z l := by
          have hsum_yz : (∑ l : Fin d, y l) + (∑ l : Fin d, z l) = ∑ l : Fin d, x l := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have := hy_le l
            dsimp only [z]
            omega
          have hsum_y : ∑ l : Fin d, y l = 1 := by
            rw [Finset.sum_eq_single j]
            · simp [y]
            · intro l _ hlj; simp [y, unitVec_ne hlj]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          omega
        have hex_z : ∃ l : Fin d, 0 < z l := by
          by_contra hall
          push Not at hall
          have h0 : ∑ l : Fin d, z l = 0 :=
            Finset.sum_eq_zero (fun l _ => Nat.eq_zero_of_le_zero (hall l))
          omega
        rcases hex_z with ⟨l0, hl0⟩
        have hwy_pos : 0 < weightN g y := by
          have hle := single_le_weightN g y j
          have : 0 < g j * y j := by simp [y, hg_pos j]
          omega
        have hwz_pos : 0 < weightN g z := by
          have hle := single_le_weightN g z l0
          have : 0 < g l0 * z l0 := Nat.mul_pos (hg_pos l0) hl0
          omega
        have hg_memS : ∀ l : Fin d, g l ∈ S := by
          intro l
          rw [← hg_closure]
          exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨l, rfl⟩)
        have hwy_S : weightN g y ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (y l))
        have hwz_S : weightN g z ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (z l))
        have hsum_w : g i = weightN g y + weightN g z := by
          rw [← hwx]
          unfold weightN
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          have := hy_le l
          dsimp only [z]
          rw [← Nat.left_distrib]
          congr 1
          omega
        exact False.elim (hgi_min.2.2 (weightN g y) (weightN g z) hwy_S hwz_S hwy_pos hwz_pos hsum_w)
    · -- x i ≥ 1 forces x i = 1 and x j = 0 for all j ≠ i
      have hsingle : g i * x i ≤ weightN g x := single_le_weightN g x i
      have hxi1 : x i = 1 := by
        have := hg_pos i
        nlinarith
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi1]
      · rw [unitVec_ne hji]
        have hpair : g i * x i + g j * x j ≤ weightN g x := by
          unfold weightN
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have := Finset.single_le_sum (f := fun l => g l * x l) (fun _ _ => Nat.zero_le _) hjmem
          omega
        have := hg_pos j
        rw [hxi1, mul_one, hwx] at hpair
        nlinarith
  rw [← hx_eq]
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, rfl⟩

theorem sum_weightR_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    ∑ x ∈ aperyDownset S hS g hg_closure hg_pos, weightR (fun i => (g i : ℝ)) x =
      ∑ r ∈ Finset.range (multiplicity S hS), (apery S hS r : ℝ) := by
  unfold aperyDownset
  rw [Finset.sum_image (aperyLexVec_injOn S hS g hg_closure hg_pos)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
      (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
    unfold weightR weightN
    push_cast
    rfl
  rw [hw, weightN_aperyLexVec]

/-- Equation (2): Exact Wilf surplus and left-element identities connecting `n`, `c`, `m`, `e`,
`β = c + m - 1`, and the normalized fiber-endpoint deficit `η = H / (m * β)`. -/
theorem wilf_surplus_and_leftCount_identities (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) {d : ℕ} (he : embeddingDim S hS = d + 1)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    let m := multiplicity S hS
    let c := conductor S hS
    let n := leftCount S hS
    let e := embeddingDim S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    let η := H / ((m : ℝ) * (β : ℝ))
    ((e : ℝ) * (n : ℝ) - (c : ℝ) = (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2) ∧
    ((n : ℝ) = (β : ℝ) * (1 + η) / (e : ℝ) - ((m : ℝ) - 1) / 2) := by
  intro m c n e β B H η
  have hmpos : 0 < m := multiplicity_pos S hS
  have hbeta_eq : β = c + m - 1 := maxApery_eq S hS hc
  have hbeta_pos : 0 < β := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbetaR : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heR_eq : (e : ℝ) = (d : ℝ) + 1 := by exact_mod_cast he
  have heR : (e : ℝ) ≠ 0 := by linarith
  have hBdown : IsDownset B := aperyDownset_isDownset S hS g hg_closure hg_pos
  have hBcard : B.card = m := card_aperyDownset S hS g hg_closure hg_pos
  have hH_eq : H = (d : ℝ) * (m : ℝ) * (β : ℝ) - ((d : ℝ) + 1) *
      ∑ r ∈ Finset.range m, (apery S hS r : ℝ) := by
    have h1 := unnormDefectR_eq hBdown (fun i => (g i : ℝ)) (β : ℝ)
    rw [hBcard, sum_weightR_aperyDownset] at h1
    exact h1
  have hcn : n ≤ c := leftCount_le_conductor S hS
  have hm1 : 1 ≤ m := hmpos
  have hbeta_cast : (β : ℝ) = (c : ℝ) + (m : ℝ) - 1 := by
    have : β + 1 = c + m := by omega
    have hcast : ((β + 1 : ℕ) : ℝ) = ((c + m : ℕ) : ℝ) := by rw [this]
    push_cast at hcast
    linarith
  have hgenus_nat := two_mul_sum_apery S hS
  have hgenus : 2 * (∑ r ∈ Finset.range m, (apery S hS r : ℝ)) =
      2 * (m : ℝ) * ((c : ℝ) - (n : ℝ)) + (m : ℝ) * ((m : ℝ) - 1) := by
    have hcast : ((2 * ∑ r ∈ Finset.range m, apery S hS r : ℕ) : ℝ) =
        ((2 * m * (c - n) + m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hgenus_nat
    push_cast [Nat.cast_sub hcn, Nat.cast_sub hm1] at hcast
    exact hcast
  have hbeta_eta : (β : ℝ) * η = H / (m : ℝ) := by
    dsimp only [η]
    field_simp
  have h2H : 2 * (H / (m : ℝ)) =
      2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1)) := by
    have hmul : 2 * H = (m : ℝ) *
        (2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
      calc 2 * H
          = 2 * (d : ℝ) * (m : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ∑ r ∈ Finset.range m, (apery S hS r : ℝ)) := by
              rw [hH_eq]; ring
        _ = (m : ℝ) * (2 * (d : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
              rw [hgenus]; ring
    field_simp [hmR]
    linarith
  have hsurp : (e : ℝ) * (n : ℝ) - (c : ℝ) =
      (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 := by
    rw [hbeta_eta]
    nlinarith [h2H, heR_eq, hbeta_cast]
  refine ⟨hsurp, ?_⟩
  have hen : (e : ℝ) * (n : ℝ) = (β : ℝ) * (1 + η) - (e : ℝ) * ((m : ℝ) - 1) / 2 := by
    nlinarith [hsurp, hbeta_cast]
  field_simp [heR] at hen ⊢
  nlinarith

/-
Section 3: Discrete Simplices, Lemma 1 (Weighted Downset Defect), and Lemma 2 (Simplex SDR)
-/

/-- The discrete standard simplex `P_h = {x ∈ ℕ^d : ∑_i x_i ≤ h}`. -/
def simplex (d h : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (h + 1))).filter
    (fun x => ∑ i : Fin d, x i ≤ h)

theorem mem_simplex_iff {d h : ℕ} {x : Fin d → ℕ} :
    x ∈ simplex d h ↔ ∑ i : Fin d, x i ≤ h := by
  unfold simplex
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hx => hx.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hxi : x i ≤ ∑ j : Fin d, x j :=
      Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem card_simplex (d h : ℕ) : (simplex d h).card = Nat.choose (h + d) d := by
  induction d generalizing h with
  | zero =>
    have heq : simplex 0 h = {0} := by
      ext x
      rw [mem_simplex_iff, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; simp
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    let sig := (Finset.range (h + 1)).sigma (fun t => simplex d (h - t))
    have hbij : sig.card = (simplex (d + 1) h).card := by
      refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨ht, hp2⟩
        have htle : p.1 ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsum2 : ∑ i : Fin d, p.2 i ≤ h - p.1 := mem_simplex_iff.mp hp2
        rw [mem_simplex_iff, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := by
          have := congrFun heq 0
          simpa using this
        have h2 : p1.2 = p2.2 := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff] at h1 h2 ⊢
        exact ⟨h1, h2.recOn (by rfl)⟩
      · intro x hx
        have hsum : ∑ i : Fin (d + 1), x i ≤ h := mem_simplex_iff.mp hx
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨⟨x 0, fun i => x i.succ⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only; exact Finset.mem_range.mpr (by omega)
        · dsimp only; rw [mem_simplex_iff]; omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
    have hockey : ∀ H : ℕ, ∑ s ∈ Finset.range (H + 1), Nat.choose (s + d) d =
        Nat.choose (H + (d + 1)) (d + 1) := by
      intro H
      induction H with
      | zero => simp
      | succ H ihH =>
        rw [Finset.sum_range_succ, ihH]
        have h1 : H + 1 + (d + 1) = (H + d + 1) + 1 := by omega
        have h2 : H + (d + 1) = H + d + 1 := by omega
        have h3 : H + 1 + d = H + d + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ (H + d + 1) d, add_comm]
    rw [← hbij, Finset.card_sigma]
    have hcongr : ∑ t ∈ Finset.range (h + 1), (simplex d (h - t)).card =
        ∑ t ∈ Finset.range (h + 1), Nat.choose ((h - t) + d) d :=
      Finset.sum_congr rfl (fun t _ => ih (h - t))
    rw [hcongr]
    have hrefl := Finset.sum_range_reflect (fun s => Nat.choose (s + d) d) (h + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, hockey h]

theorem card_simplex_zero (d : ℕ) : (simplex d 0).card = 1 := by
  rw [card_simplex, zero_add, Nat.choose_self]

theorem card_simplex_one (d : ℕ) : (simplex d 1).card = d + 1 := by
  rw [card_simplex, add_comm 1 d, Nat.choose_succ_self_right]

/-- Off-axis fiber family along one high coordinate `ia ≠ iG` inside a full sublevel set `B`. -/
noncomputable def offAxisSet {d : ℕ} (g : Fin d → ℝ) (β : ℝ) (h : ℕ) (ia iG : Fin d) :
    Finset (Fin d → ℕ) :=
  let s : ℕ → ℕ := fun k => Nat.floor ((β - ((k : ℝ) + 1) * g iG) / g ia) + 1
  let pt : ℕ → ℕ → (Fin d → ℕ) := fun u t => Function.update (Function.update 0 ia u) iG t
  (Finset.range h).biUnion (fun k => (Finset.range (k + 1)).image (pt (s k)))

lemma offAxisSet_spec {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {g : Fin d → ℝ} (hg : ∀ i : Fin d, 0 < g i) {β : ℝ}
    (hB_iff : ∀ z : Fin d → ℕ, z ∈ B ↔ weightR g z ≤ β)
    {h : ℕ} {ia iG : Fin d} (hia_ne : ia ≠ iG)
    (ha_bound : ((h : ℝ) + 1) * g ia ≤ β)
    (hG_le : (h : ℝ) * g iG ≤ β) (hG_gt : β < ((h : ℝ) + 1) * g iG) :
    offAxisSet g β h ia iG ⊆ B ∧
    (∀ x ∈ offAxisSet g β h ia iG, 1 ≤ x ia ∧ ∀ j : Fin d, j ≠ ia → j ≠ iG → x j = 0) ∧
    ((h : ℝ) * ((h : ℝ) + 1) / 2) * (g iG - g ia) ≤
      ∑ x ∈ offAxisSet g β h ia iG, (β - weightR g (Function.update x iG (fiberLen B iG x))) := by
  let a := g ia
  let G := g iG
  have ha_pos : 0 < a := hg ia
  have ha_lt_G : a < G := by
    have : ((h : ℝ) + 1) * a < ((h : ℝ) + 1) * G := lt_of_le_of_lt ha_bound hG_gt
    have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    nlinarith
  let s : ℕ → ℕ := fun k => Nat.floor ((β - ((k : ℝ) + 1) * G) / a) + 1
  have hs_pos : ∀ k : ℕ, 1 ≤ s k := fun _ => by dsimp only [s]; omega
  have hs_bounds : ∀ k < h,
      ((k : ℝ) + 1) * G - a ≤ β - (s k : ℝ) * a ∧
      β - (s k : ℝ) * a < ((k : ℝ) + 1) * G := by
    intro k hk
    have hk1 : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hk
    have hnum_nn : 0 ≤ (β - ((k : ℝ) + 1) * G) / a := by
      apply div_nonneg _ (le_of_lt ha_pos); nlinarith
    have hfl_le := Nat.floor_le hnum_nn
    have hfl_lt := Nat.lt_floor_add_one ((β - ((k : ℝ) + 1) * G) / a)
    have hsk_cast : (s k : ℝ) = (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) + 1 := by
      dsimp only [s]; push_cast; rfl
    have hmul1 : (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) * a ≤
        β - ((k : ℝ) + 1) * G := (le_div_iff₀ ha_pos).mp hfl_le
    have hmul2 : β - ((k : ℝ) + 1) * G < (s k : ℝ) * a := by
      rw [hsk_cast]; exact (div_lt_iff₀ ha_pos).mp hfl_lt
    constructor <;> nlinarith
  have hs_inj : ∀ k1 < h, ∀ k2 < h, s k1 = s k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 hseq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk12 : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
      have hb1 := (hs_bounds k1 hk1).2; have hb2 := (hs_bounds k2 hk2).1
      rw [hseq] at hb1; nlinarith
    · have hk21 : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
      have hb1 := (hs_bounds k1 hk1).1; have hb2 := (hs_bounds k2 hk2).2
      rw [hseq] at hb1; nlinarith
  let pt : ℕ → ℕ → (Fin d → ℕ) := fun u t => Function.update (Function.update 0 ia u) iG t
  have hpt_ia : ∀ u t : ℕ, pt u t ia = u := fun u t => by simp [pt, Function.update_of_ne hia_ne]
  have hpt_iG : ∀ u t : ℕ, pt u t iG = t := fun u t => by simp [pt]
  have hpt_other : ∀ u t : ℕ, ∀ j : Fin d, j ≠ ia → j ≠ iG → pt u t j = 0 := by
    intro u t j h1 h2; simp [pt, Function.update_of_ne h2, Function.update_of_ne h1]
  have hpt_weight : ∀ u t : ℕ, weightR g (pt u t) = (u : ℝ) * a + (t : ℝ) * G := by
    intro u t; dsimp only [pt]
    rw [weightR_update, weightR_update, weightR_zero]
    simp only [Function.update_of_ne hia_ne.symm, Pi.zero_apply, Nat.cast_zero]; ring
  let Foff : ℕ → Finset (Fin d → ℕ) := fun k => (Finset.range (k + 1)).image (pt (s k))
  have hU_eq : offAxisSet g β h ia iG = (Finset.range h).biUnion Foff := rfl
  have hL_off : ∀ k < h, ∀ t ≤ k, fiberLen B iG (pt (s k) t) = k := by
    intro k hk t htk
    have hb := hs_bounds k hk
    have hsk_k_B : pt (s k) k ∈ B := (hB_iff _).mpr (by rw [hpt_weight]; linarith [hb.1, ha_lt_G])
    have hsk_k1_notB : pt (s k) (k + 1) ∉ B := by rw [hB_iff, hpt_weight]; push_cast; linarith [hb.2]
    have hupd_eq : ∀ r : ℕ, Function.update (pt (s k) t) iG r = pt (s k) r := by
      intro r; dsimp only [pt]; rw [Function.update_idem]
    have hpt_B : pt (s k) t ∈ B := (hB_iff _).mpr (by
      rw [hpt_weight]; have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
      nlinarith [hb.1, ha_lt_G])
    apply le_antisymm
    · by_contra hgt
      have hin := (update_mem_iff_le_fiberLen hB iG hpt_B (k + 1)).mpr (by omega)
      rw [hupd_eq] at hin; exact hsk_k1_notB hin
    · have hin : Function.update (pt (s k) t) iG k ∈ B := by rw [hupd_eq]; exact hsk_k_B
      exact (update_mem_iff_le_fiberLen hB iG hpt_B k).mp hin
  have hFoff_sub : ∀ k ∈ Finset.range h, Foff k ⊆ B := by
    intro k hk x hx
    have hklt : k < h := Finset.mem_range.mp hk
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htle
    rw [hB_iff, hpt_weight]; nlinarith [(hs_bounds k hklt).1, ha_lt_G]
  have hdisj_off : Set.PairwiseDisjoint (Finset.range h : Set ℕ) Foff := by
    intro k1 hk1 k2 hk2 hne
    change Disjoint (Foff k1) (Foff k2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t2, _, heq⟩
    have hia_eq : s k1 = s k2 := by
      have := congrFun heq ia; rw [hpt_ia, hpt_ia] at this; exact this.symm
    exact hne (hs_inj k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hia_eq)
  refine ⟨Finset.biUnion_subset.mpr hFoff_sub, ?_, ?_⟩
  · intro x hx
    rw [hU_eq, Finset.mem_biUnion] at hx
    rcases hx with ⟨k, _, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨t, _, rfl⟩
    exact ⟨by rw [hpt_ia]; exact hs_pos k, fun j h1 h2 => hpt_other (s k) t j h1 h2⟩
  · let slk : (Fin d → ℕ) → ℝ :=
      fun x => β - weightR g (Function.update x iG (fiberLen B iG x))
    have hsum_off_k : ∀ k ∈ Finset.range h,
        ((k : ℝ) + 1) * (G - a) ≤ ∑ x ∈ Foff k, slk x := by
      intro k hk
      have hklt : k < h := Finset.mem_range.mp hk
      have hinjk : Set.InjOn (pt (s k)) (Finset.range (k + 1)) := by
        intro t1 _ t2 _ heq; have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
      rw [Finset.sum_image hinjk]
      calc ((k : ℝ) + 1) * (G - a)
          = ∑ _t ∈ Finset.range (k + 1), (G - a) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ t ∈ Finset.range (k + 1), slk (pt (s k) t) := by
              refine Finset.sum_le_sum (fun t ht => ?_)
              have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
              dsimp only [slk]
              rw [hL_off k hklt t htle]
              have : Function.update (pt (s k) t) iG k = pt (s k) k := by
                dsimp only [pt]; rw [Function.update_idem]
              rw [this, hpt_weight]
              linarith [(hs_bounds k hklt).1]
    have hsum_Uoff : (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) * (G - a) ≤
        ∑ x ∈ (Finset.range h).biUnion Foff, slk x := by
      rw [Finset.sum_mul, Finset.sum_biUnion hdisj_off]
      exact Finset.sum_le_sum hsum_off_k
    have htri : 2 * (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) = (h : ℝ) * ((h : ℝ) + 1) := by
      have hnat : (∑ k ∈ Finset.range h, k) * 2 + 2 * h = h * (h + 1) := by
        rw [Finset.sum_range_id_mul_two]
        rcases h with _ | h'
        · simp
        · simp only [Nat.add_sub_cancel]; ring
      have hcast : ((∑ k ∈ Finset.range h, k : ℕ) : ℝ) * 2 + 2 * (h : ℝ) =
          (h : ℝ) * ((h : ℝ) + 1) := by exact_mod_cast hnat
      have hsplit : ∑ k ∈ Finset.range h, ((k : ℝ) + 1) =
          (∑ k ∈ Finset.range h, (k : ℝ)) + (h : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast at hcast
      linarith
    rw [hU_eq]
    nlinarith [hsum_Uoff, htri, ha_lt_G]

lemma axisSet_spec {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {g : Fin d → ℝ} {β : ℝ}
    (hB_iff : ∀ z : Fin d → ℕ, z ∈ B ↔ weightR g z ≤ β)
    {h : ℕ} {iG : Fin d}
    (hG_le : (h : ℝ) * g iG ≤ β) (hG_gt : β < ((h : ℝ) + 1) * g iG) :
    let Faxis := (Finset.range (h + 1)).image (fun t => Function.update (0 : Fin d → ℕ) iG t)
    Faxis ⊆ B ∧
    (∀ x ∈ Faxis, ∀ j : Fin d, j ≠ iG → x j = 0) ∧
    ∑ x ∈ Faxis, (β - weightR g (Function.update x iG (fiberLen B iG x))) =
      ((h : ℝ) + 1) * (β - (h : ℝ) * g iG) := by
  intro Faxis
  let pt0 : ℕ → (Fin d → ℕ) := fun t => Function.update 0 iG t
  have hpt_iG : ∀ t : ℕ, pt0 t iG = t := fun t => by simp [pt0]
  have hpt_other : ∀ t : ℕ, ∀ j : Fin d, j ≠ iG → pt0 t j = 0 := fun t j hj => by
    simp [pt0, Function.update_of_ne hj]
  have hpt_w : ∀ t : ℕ, weightR g (pt0 t) = (t : ℝ) * g iG := by
    intro t; dsimp only [pt0]; rw [weightR_update, weightR_zero]; simp; ring
  have hL : ∀ t ≤ h, fiberLen B iG (pt0 t) = h := by
    intro t hth
    have h0h_B : pt0 h ∈ B := (hB_iff _).mpr (by rw [hpt_w]; exact hG_le)
    have h0h1_notB : pt0 (h + 1) ∉ B := by rw [hB_iff, hpt_w]; push_cast; linarith
    have hupd_eq : ∀ r : ℕ, Function.update (pt0 t) iG r = pt0 r := fun r => by
      dsimp only [pt0]; rw [Function.update_idem]
    have hpt_B : pt0 t ∈ B := (hB_iff _).mpr (by
      rw [hpt_w]; have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast hth
      have hGnn : 0 ≤ g iG := by
        have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        nlinarith
      nlinarith)
    apply le_antisymm
    · by_contra hgt
      have hin := (update_mem_iff_le_fiberLen hB iG hpt_B (h + 1)).mpr (by omega)
      rw [hupd_eq] at hin; exact h0h1_notB hin
    · have hin : Function.update (pt0 t) iG h ∈ B := by rw [hupd_eq]; exact h0h_B
      exact (update_mem_iff_le_fiberLen hB iG hpt_B h).mp hin
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast htle
    change pt0 t ∈ B; rw [hB_iff, hpt_w]
    have hGnn : 0 ≤ g iG := by nlinarith [show (0 : ℝ) ≤ (h : ℝ) by positivity, show 0 ≤ β by nlinarith [show (0 : ℝ) ≤ (h : ℝ) by positivity]]
    nlinarith
  · intro x hx j hj
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hpt_other t j hj
  · have hinj0 : Set.InjOn pt0 (Finset.range (h + 1)) := by
      intro t1 _ t2 _ heq; have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
    change ∑ x ∈ (Finset.range (h + 1)).image pt0, _ = _
    rw [Finset.sum_image hinj0]
    have hcongr : ∑ t ∈ Finset.range (h + 1),
        (β - weightR g (Function.update (pt0 t) iG (fiberLen B iG (pt0 t)))) =
        ∑ _t ∈ Finset.range (h + 1), (β - (h : ℝ) * g iG) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [hL t htle]
      have : Function.update (pt0 t) iG h = pt0 h := by dsimp only [pt0]; rw [Function.update_idem]
      rw [this, hpt_w]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring

theorem weighted_downset_defect_ge_max {d : ℕ} (hd : 3 ≤ d)
    (B : Finset (Fin d → ℕ)) (hB : IsDownset B)
    (hunits : ∀ i : Fin d, unitVec i ∈ B)
    (g : Fin d → ℝ) (hg : ∀ i : Fin d, 0 < g i)
    (β : ℝ) (hβ_ub : ∀ x ∈ B, weightR g x ≤ β)
    (hnot_simplex : ∀ h : ℕ, B ≠ simplex d h) :
    β ≤ unnormDefectR B g β := by
  let i0 : Fin d := ⟨0, by omega⟩
  have hgi_le_β : ∀ i : Fin d, g i ≤ β := by
    intro i; rw [← weightR_unitVec g i]; exact hβ_ub (unitVec i) (hunits i)
  have hβ_pos : 0 < β := lt_of_lt_of_le (hg i0) (hgi_le_β i0)
  have hslack_nonneg : ∀ (i : Fin d) {x : Fin d → ℕ}, x ∈ B →
      0 ≤ β - weightR g (Function.update x i (fiberLen B i x)) := by
    intro i x hx; linarith [hβ_ub _ (update_fiberLen_mem hB i hx)]
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let gmin := Finset.univ.inf' huniv_ne g
  have hgmin_pos : 0 < gmin := by
    rcases Finset.exists_mem_eq_inf' huniv_ne g with ⟨i, _, heq⟩
    change 0 < Finset.inf' Finset.univ huniv_ne g; rw [heq]; exact hg i
  have hgmin_le : ∀ i : Fin d, gmin ≤ g i := fun i => Finset.inf'_le g (Finset.mem_univ i)
  let K := Nat.floor (β / gmin) + 1
  let Below := (Fintype.piFinset (fun _ : Fin d => Finset.range K)).filter
    (fun z => weightR g z ≤ β)
  have hmem_Below : ∀ z : Fin d → ℕ, z ∈ Below ↔ weightR g z ≤ β := by
    intro z; unfold Below
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun hz => hz.2, fun hw => ⟨fun i => ?_, hw⟩⟩
    have hsingle : g i * (z i : ℝ) ≤ weightR g z :=
      Finset.single_le_sum (f := fun j => g j * (z j : ℝ))
        (fun j _ => mul_nonneg (le_of_lt (hg j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have hgm : gmin * (z i : ℝ) ≤ β := by
      nlinarith [mul_le_mul_of_nonneg_right (hgmin_le i) (Nat.cast_nonneg (z i))]
    have hdiv : (z i : ℝ) ≤ β / gmin := (le_div_iff₀ hgmin_pos).mpr (by linarith)
    have hlt_fl : β / gmin < (Nat.floor (β / gmin) : ℝ) + 1 := Nat.lt_floor_add_one (β / gmin)
    have hcast : (z i : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
    exact_mod_cast hcast
  by_cases hhole : (Below \ B).Nonempty
  · rcases Finset.exists_min_image (Below \ B) (fun z => ∑ i : Fin d, z i) hhole with
      ⟨z0, hz0_diff, hz0_min⟩
    have hz0_Below : z0 ∈ Below := (Finset.mem_sdiff.mp hz0_diff).1
    have hz0_notB : z0 ∉ B := (Finset.mem_sdiff.mp hz0_diff).2
    have hwz0 : weightR g z0 ≤ β := (hmem_Below z0).mp hz0_Below
    have hdeg_pos : 1 ≤ ∑ i : Fin d, z0 i := by
      by_contra h0
      have hall0 : ∀ i : Fin d, z0 i = 0 := fun i => by
        have := Finset.single_le_sum (f := z0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hz0_eq : z0 = 0 := funext hall0
      rw [hz0_eq] at hz0_notB; exact hz0_notB hB.1
    have hcoord_lb : ∀ i : Fin d,
        (z0 i : ℝ) * (β - weightR g z0 + g i) ≤
          ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) := by
      intro i
      rcases Nat.eq_zero_or_pos (z0 i) with hzi0 | hzipos
      · rw [hzi0, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg (fun x hx => hslack_nonneg i hx)
      · let y := Function.update z0 i (z0 i - 1)
        have hwy : weightR g y = weightR g z0 - g i := by
          rw [weightR_update]
          have hcast : ((z0 i - 1 : ℕ) : ℝ) = (z0 i : ℝ) - 1 := by
            rw [Nat.cast_sub hzipos, Nat.cast_one]
          rw [hcast]; ring
        have hy_Below : y ∈ Below := (hmem_Below y).mpr (by linarith [hg i])
        have hdegy : ∑ j : Fin d, y j < ∑ j : Fin d, z0 j := by
          have h1 : ∑ j : Fin d, y j = (z0 i - 1) + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [y, Function.update_self]; congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have h2 : ∑ j : Fin d, z0 j = z0 i + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          omega
        have hy_B : y ∈ B := by
          by_contra hy_notB
          exact not_le_of_gt hdegy (hz0_min y (Finset.mem_sdiff.mpr ⟨hy_Below, hy_notB⟩))
        have hLy : fiberLen B i y = z0 i - 1 := by
          apply le_antisymm
          · by_contra hgt
            have hz0_in : Function.update y i (z0 i) ∈ B :=
              (update_mem_iff_le_fiberLen hB i hy_B (z0 i)).mpr (by omega)
            have hupd : Function.update y i (z0 i) = z0 := by
              dsimp only [y]; rw [Function.update_idem, Function.update_eq_self]
            rw [hupd] at hz0_in; exact hz0_notB hz0_in
          · have hy_upd : Function.update y i (z0 i - 1) ∈ B := by
              dsimp only [y]; rw [Function.update_idem]; exact hy_B
            exact (update_mem_iff_le_fiberLen hB i hy_B (z0 i - 1)).mp hy_upd
        let Fi := (Finset.range (z0 i)).image (fun t => Function.update z0 i t)
        have hFi_sub : Fi ⊆ B := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htle : t ≤ z0 i - 1 := by have := Finset.mem_range.mp ht; omega
          have heq_upd : Function.update z0 i t = Function.update y i t := by
            dsimp only [y]; rw [Function.update_idem]
          rw [heq_upd, update_mem_iff_le_fiberLen hB i hy_B, hLy]; exact htle
        have hFi_inj : Set.InjOn (fun t : ℕ => Function.update z0 i t) (Finset.range (z0 i)) := by
          intro t1 _ t2 _ heq; have := congrFun heq i; simpa using this
        have hFi_sum : ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) =
            (z0 i : ℝ) * (β - weightR g z0 + g i) := by
          rw [Finset.sum_image hFi_inj]
          have hcongr : ∑ t ∈ Finset.range (z0 i),
              (β - weightR g (Function.update (Function.update z0 i t) i
                (fiberLen B i (Function.update z0 i t)))) =
              ∑ _t ∈ Finset.range (z0 i), (β - weightR g z0 + g i) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hL : fiberLen B i (Function.update z0 i t) = z0 i - 1 := by
              rw [fiberLen_update]; dsimp only [y] at hLy; rw [fiberLen_update] at hLy; exact hLy
            rw [hL, Function.update_idem]
            change β - weightR g y = β - weightR g z0 + g i; linarith [hwy]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (z0 i : ℝ) * (β - weightR g z0 + g i)
            = ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) := hFi_sum.symm
          _ ≤ ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hFi_sub (fun x hx _ => hslack_nonneg i hx)
    have hsum_lb : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) ≤ unnormDefectR B g β :=
      Finset.sum_le_sum (fun i _ => hcoord_lb i)
    have hident : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
        (∑ i : Fin d, (z0 i : ℝ)) * (β - weightR g z0) + weightR g z0 := by
      have h1 : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
          (∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0)) + ∑ i : Fin d, g i * (z0 i : ℝ) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, ← Finset.sum_mul]; rfl
    have hdegR : (1 : ℝ) ≤ ∑ i : Fin d, (z0 i : ℝ) := by exact_mod_cast hdeg_pos
    nlinarith [hsum_lb, hident, hwz0, hdegR]
  · have hB_iff : ∀ z : Fin d → ℕ, z ∈ B ↔ weightR g z ≤ β := by
      intro z; refine ⟨fun hz => hβ_ub z hz, fun hw => ?_⟩
      by_contra hnotB; exact hhole ⟨z, Finset.mem_sdiff.mpr ⟨(hmem_Below z).mpr hw, hnotB⟩⟩
    let hc : Fin d → ℕ := fun i => Nat.floor (β / g i)
    have hhc_pos : ∀ i : Fin d, 1 ≤ hc i := fun i =>
      Nat.le_floor (by simpa using (one_le_div (hg i)).mpr (hgi_le_β i))
    have hhc_le : ∀ i : Fin d, (hc i : ℝ) * g i ≤ β := fun i =>
      (le_div_iff₀ (hg i)).mp (Nat.floor_le (div_nonneg (le_of_lt hβ_pos) (le_of_lt (hg i))))
    have hhc_gt : ∀ i : Fin d, β < ((hc i : ℝ) + 1) * g i := fun i =>
      (div_lt_iff₀ (hg i)).mp (Nat.lt_floor_add_one (β / g i))
    rcases Finset.exists_mem_eq_inf' huniv_ne hc with ⟨iG, _, hiG_eq⟩
    let h := hc iG
    have hh_le_all : ∀ i : Fin d, h ≤ hc i := fun i => by
      dsimp only [h]; rw [← hiG_eq]; exact Finset.inf'_le hc (Finset.mem_univ i)
    by_cases hall_eq : ∀ i : Fin d, hc i = h
    · exfalso
      apply hnot_simplex h
      ext x; rw [hB_iff, mem_simplex_iff]
      constructor
      · intro hw; by_contra hsum_gt
        have hsumR : ((h : ℝ) + 1) ≤ ∑ i : Fin d, (x i : ℝ) := by
          exact_mod_cast (show h + 1 ≤ ∑ i : Fin d, x i by omega)
        have hhex : ∃ j : Fin d, 0 < x j := by
          by_contra hall0; push Not at hall0
          have h0 : ∑ i : Fin d, x i = 0 :=
            Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall0 i))
          omega
        rcases hhex with ⟨j0, hj0⟩
        have hstrict : (β / ((h : ℝ) + 1)) * (∑ i : Fin d, (x i : ℝ)) < weightR g x := by
          rw [Finset.mul_sum]; unfold weightR
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
          · have hgi_gt : β / ((h : ℝ) + 1) < g i := by
              have := hhc_gt i; rw [hall_eq i] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right (le_of_lt hgi_gt) (Nat.cast_nonneg _)
          · have hgj_gt : β / ((h : ℝ) + 1) < g j0 := by
              have := hhc_gt j0; rw [hall_eq j0] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            exact mul_lt_mul_of_pos_right hgj_gt (Nat.cast_pos.mpr hj0)
        have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        have h1 : (β / ((h : ℝ) + 1)) * ((h : ℝ) + 1) = β := div_mul_cancel₀ β (ne_of_gt hh1pos)
        nlinarith [mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hh1pos))]
      · intro hsum_le
        have hsumR : (∑ i : Fin d, (x i : ℝ)) ≤ (h : ℝ) := by exact_mod_cast hsum_le
        have hhRpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (hhc_pos iG)
        calc weightR g x = ∑ i : Fin d, g i * (x i : ℝ) := rfl
          _ ≤ ∑ i : Fin d, (β / (h : ℝ)) * (x i : ℝ) := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                ((le_div_iff₀ hhRpos).mpr (by have := hhc_le i; rw [hall_eq i] at this; linarith))
                (Nat.cast_nonneg _)
          _ = (β / (h : ℝ)) * ∑ i : Fin d, (x i : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (β / (h : ℝ)) * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hhRpos))
          _ = β := div_mul_cancel₀ β (ne_of_gt hhRpos)
    · push Not at hall_eq
      rcases hall_eq with ⟨ia0, hia0_ne⟩
      let Slow := (Finset.univ : Finset (Fin d)).filter (fun i => hc i = h)
      let Shigh := (Finset.univ : Finset (Fin d)).filter (fun i => h < hc i)
      have hdisj_lh : Disjoint Slow Shigh := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion_lh : Slow ∪ Shigh = Finset.univ := by
        ext i; simp only [Finset.mem_union, Slow, Shigh, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases eq_or_lt_of_le (hh_le_all i) with heq | hlt
        · exact Or.inl heq.symm
        · exact Or.inr hlt
      have hcard_lh : Slow.card + Shigh.card = d := by
        rw [← Finset.card_union_of_disjoint hdisj_lh, hunion_lh, Finset.card_univ, Fintype.card_fin]
      have hia0_high : ia0 ∈ Shigh :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ia0, lt_of_le_of_ne (hh_le_all ia0) (Ne.symm hia0_ne)⟩
      have hiG_low : iG ∈ Slow := Finset.mem_filter.mpr ⟨Finset.mem_univ iG, rfl⟩
      by_cases hlow2 : 2 ≤ Slow.card
      · obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < Slow.card)
        have hpair : ∀ il ∈ Slow,
            β / 2 ≤ ∑ x ∈ B, (β - weightR g (Function.update x il (fiberLen B il x))) := by
          intro il hil
          have hil_eq : hc il = h := (Finset.mem_filter.mp hil).2
          have hia0_gt : h < hc ia0 := (Finset.mem_filter.mp hia0_high).2
          have hne : ia0 ≠ il := fun he => by subst he; omega
          have ha_bd : ((h : ℝ) + 1) * g ia0 ≤ β := by
            have : ((h : ℝ) + 1) ≤ (hc ia0 : ℝ) := by exact_mod_cast (show h + 1 ≤ hc ia0 by omega)
            nlinarith [hhc_le ia0]
          have hG_le' : (h : ℝ) * g il ≤ β := by simpa [hil_eq] using hhc_le il
          have hG_gt' : β < ((h : ℝ) + 1) * g il := by simpa [hil_eq] using hhc_gt il
          obtain ⟨hax_sub, hax_zero, hax_sum⟩ := axisSet_spec hB hB_iff hG_le' hG_gt'
          obtain ⟨hof_sub, hof_pos, hof_sum⟩ := offAxisSet_spec hB hg hB_iff hne ha_bd hG_le' hG_gt'
          let Faxis := (Finset.range (h + 1)).image (fun t => Function.update (0 : Fin d → ℕ) il t)
          have hdisj : Disjoint Faxis (offAxisSet g β h ia0 il) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have h0 := hax_zero x hx1 ia0 hne
            have h1 := (hof_pos x hx2).1; omega
          have hsub : Faxis ∪ offAxisSet g β h ia0 il ⊆ B := Finset.union_subset hax_sub hof_sub
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x hx _ => hslack_nonneg il hx)
          rw [Finset.sum_union hdisj, hax_sum] at hsum
          have hhR_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          nlinarith [hsum, hof_sum, ha_bd, hG_le',
            mul_le_mul_of_nonneg_left ha_bd hhR_nn,
            mul_le_mul_of_nonneg_left hG_le' (by linarith : (0 : ℝ) ≤ (h : ℝ) + 1)]
        have hb1 := hpair i1 hi1
        have hb2 := hpair i2 hi2
        have hsub_u : ({i1, i2} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_u := Finset.sum_le_sum_of_subset_of_nonneg hsub_u
          (fun i _ _ => Finset.sum_nonneg (fun x hx => hslack_nonneg i hx))
        rw [Finset.sum_pair hi12] at hsum_u
        unfold unnormDefectR
        linarith
      · have hhigh2 : 2 ≤ Shigh.card := by omega
        obtain ⟨ia1, hia1, ia2, hia2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Shigh.card)
        have hia1_gt : h < hc ia1 := (Finset.mem_filter.mp hia1).2
        have hia2_gt : h < hc ia2 := (Finset.mem_filter.mp hia2).2
        have hne1 : ia1 ≠ iG := fun he => by subst he; exact Nat.lt_irrefl h hia1_gt
        have hne2 : ia2 ≠ iG := fun he => by subst he; exact Nat.lt_irrefl h hia2_gt
        have ha1_bd : ((h : ℝ) + 1) * g ia1 ≤ β := by
          have : ((h : ℝ) + 1) ≤ (hc ia1 : ℝ) := by exact_mod_cast (show h + 1 ≤ hc ia1 by omega)
          nlinarith [hhc_le ia1]
        have ha2_bd : ((h : ℝ) + 1) * g ia2 ≤ β := by
          have : ((h : ℝ) + 1) ≤ (hc ia2 : ℝ) := by exact_mod_cast (show h + 1 ≤ hc ia2 by omega)
          nlinarith [hhc_le ia2]
        have hG_le : (h : ℝ) * g iG ≤ β := hhc_le iG
        have hG_gt : β < ((h : ℝ) + 1) * g iG := hhc_gt iG
        obtain ⟨hax_sub, hax_zero, hax_sum⟩ := axisSet_spec hB hB_iff hG_le hG_gt
        obtain ⟨hof1_sub, hof1_pos, hof1_sum⟩ := offAxisSet_spec hB hg hB_iff hne1 ha1_bd hG_le hG_gt
        obtain ⟨hof2_sub, hof2_pos, hof2_sum⟩ := offAxisSet_spec hB hg hB_iff hne2 ha2_bd hG_le hG_gt
        let Faxis := (Finset.range (h + 1)).image (fun t => Function.update (0 : Fin d → ℕ) iG t)
        let U1 := offAxisSet g β h ia1 iG
        let U2 := offAxisSet g β h ia2 iG
        have hdisj01 : Disjoint Faxis U1 := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          have := hax_zero x hx0 ia1 hne1; have := (hof1_pos x hx1).1; omega
        have hdisj02 : Disjoint Faxis U2 := by
          rw [Finset.disjoint_left]; intro x hx0 hx2
          have := hax_zero x hx0 ia2 hne2; have := (hof2_pos x hx2).1; omega
        have hdisj12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hpos1 := (hof1_pos x hx1).1
          have hzero1 := (hof2_pos x hx2).2 ia1 h12 hne1
          omega
        have hdisj_all : Disjoint (Faxis ∪ U1) U2 :=
          Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
        have hsub : (Faxis ∪ U1) ∪ U2 ⊆ B :=
          Finset.union_subset (Finset.union_subset hax_sub hof1_sub) hof2_sub
        have hsum_iG := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => hslack_nonneg iG hx)
        rw [Finset.sum_union hdisj_all, Finset.sum_union hdisj01, hax_sum] at hsum_iG
        have hiG_le_H : ∑ x ∈ B, (β - weightR g (Function.update x iG (fiberLen B iG x))) ≤
            unnormDefectR B g β :=
          Finset.single_le_sum
            (f := fun i => ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))))
            (fun i _ => Finset.sum_nonneg (fun x hx => hslack_nonneg i hx))
            (Finset.mem_univ iG)
        have hhR_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        nlinarith [hiG_le_H, hsum_iG, hof1_sum, hof2_sum,
          mul_le_mul_of_nonneg_left ha1_bd hhR_nn,
          mul_le_mul_of_nonneg_left ha2_bd hhR_nn]
/-- Signed test set `D = {z ∈ ℤ^d : |z^+|_1 ≤ h - 1, |z^-|_1 ≤ 1}` for Lemma 2. -/
noncomputable def signedSimplexTest (d h : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-1 : ℤ) (h : ℤ))).filter
    (fun z => (∑ i : Fin d, Int.toNat (z i) ≤ h - 1) ∧
              (∑ i : Fin d, Int.toNat (-z i) ≤ 1))

theorem int_eq_toNat_sub_toNat_neg (z : ℤ) :
    (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by
  omega

theorem toNat_sub_le_add (a b : ℤ) :
    Int.toNat (a - b) ≤ Int.toNat a + Int.toNat (-b) := by
  omega

theorem card_simplex_lt_signedSimplexTest {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h) :
    (simplex d h).card < (signedSimplexTest d h).card := by
  let S0 := simplex d (h - 1)
  let Fh := (simplex d h).filter (fun y => ∑ j : Fin d, y j = h)
  have hsplit_Ph : simplex d h = S0 ∪ Fh := by
    ext y
    simp only [Finset.mem_union, S0, Fh, Finset.mem_filter, mem_simplex_iff]
    omega
  have hdisj_Ph : Disjoint S0 Fh := by
    rw [Finset.disjoint_left]
    intro y hy0 hyF
    have h1 := mem_simplex_iff.mp hy0
    have h2 := (Finset.mem_filter.mp hyF).2
    omega
  have hcard_Ph : (simplex d h).card = S0.card + Fh.card := by
    rw [hsplit_Ph, Finset.card_union_of_disjoint hdisj_Ph]
  let SigA : Finset (Fin d × (Fin d → ℕ)) :=
    ((Finset.univ : Finset (Fin d)) ×ˢ S0).filter (fun p => p.2 p.1 = 0)
  let emb0 : (Fin d → ℕ) → (Fin d → ℤ) := fun x j => (x j : ℤ)
  let emb1 : (Fin d × (Fin d → ℕ)) → (Fin d → ℤ) :=
    fun p => Function.update (fun j => (p.2 j : ℤ)) p.1 (-1)
  let D0 := S0.image emb0
  let D1 := SigA.image emb1
  have hD0_card : D0.card = S0.card := by
    refine Finset.card_image_of_injOn (fun x1 _ x2 _ heq => ?_)
    funext j
    have := congrFun heq j
    dsimp only [emb0] at this
    exact_mod_cast this
  have hD1_card : D1.card = SigA.card := by
    refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
    have hx1_0 : p1.2 p1.1 = 0 := (Finset.mem_filter.mp hp1).2
    have hx2_0 : p2.2 p2.1 = 0 := (Finset.mem_filter.mp hp2).2
    have hi_eq : p1.1 = p2.1 := by
      by_contra hne
      have hval := congrFun heq p1.1
      dsimp only [emb1] at hval
      rw [Function.update_self, Function.update_of_ne hne] at hval
      omega
    have hx_eq : p1.2 = p2.2 := by
      funext j
      by_cases hj : j = p1.1
      · rw [hj, hx1_0, hi_eq, hx2_0]
      · have hval := congrFun heq j
        dsimp only [emb1] at hval
        have hj2 : j ≠ p2.1 := by rwa [← hi_eq]
        rw [Function.update_of_ne hj, Function.update_of_ne hj2] at hval
        exact_mod_cast hval
    exact Prod.ext hi_eq hx_eq
  have hdisj_D : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨p, _, heq⟩
    have hval := congrFun heq p.1
    dsimp only [emb0, emb1] at hval
    rw [Function.update_self] at hval
    omega
  have hD_sub : D0 ∪ D1 ⊆ signedSimplexTest d h := by
    rw [Finset.union_subset_iff]
    constructor
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hsum : ∑ i : Fin d, x i ≤ h - 1 := mem_simplex_iff.mp hx
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hxi : x i ≤ ∑ j : Fin d, x j :=
          Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [emb0]; omega
      · have : ∀ i : Fin d, Int.toNat (emb0 x i) = x i := fun i => by simp [emb0]
        simp only [this]; exact hsum
      · have : ∀ i : Fin d, Int.toNat (-emb0 x i) = 0 := fun i => by dsimp only [emb0]; omega
        simp [this]
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hxi0⟩
      have hxS0 : p.2 ∈ S0 := (Finset.mem_product.mp hp_prod).2
      have hsum : ∑ j : Fin d, p.2 j ≤ h - 1 := mem_simplex_iff.mp hxS0
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        by_cases hjp : j = p.1
        · subst hjp; simp [emb1]
        · dsimp only [emb1]; rw [Function.update_of_ne hjp]
          have hxj : p.2 j ≤ ∑ l : Fin d, p.2 l :=
            Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
      · have hpos_eq : ∀ j : Fin d, Int.toNat (emb1 p j) = p.2 j := by
          intro j
          by_cases hjp : j = p.1
          · subst hjp; simp [emb1, hxi0]
          · dsimp only [emb1]; rw [Function.update_of_ne hjp]; simp
        simp only [hpos_eq]; exact hsum
      · have hneg_sum : ∑ j : Fin d, Int.toNat (-emb1 p j) = 1 := by
          rw [Finset.sum_eq_single p.1]
          · simp [emb1]
          · intro j _ hjp
            dsimp only [emb1]; rw [Function.update_of_ne hjp]; omega
          · intro ha; exact False.elim (ha (Finset.mem_univ p.1))
        omega
  -- Strict injection Fh → SigA missing (1, unitVec 0)
  have hFh_lt_SigA : Fh.card < SigA.card := by
    have hpos_Fh : ∀ y ∈ Fh, (Finset.univ.filter (fun j : Fin d => 0 < y j)).Nonempty := by
      intro y hy
      have hsum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      by_contra hempty
      have hall0 : ∀ j : Fin d, y j = 0 := by
        intro j
        by_contra hjne
        exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hjne⟩⟩
      have h0 : ∑ j : Fin d, y j = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
      omega
    let phi : (Fin d → ℕ) → (Fin d × (Fin d → ℕ)) := fun y =>
      if hy : y ∈ Fh then
        let imin := (Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)
        (imin, Function.update y imin 0)
      else (⟨0, by omega⟩, 0)
    have hphi_maps : Fh.image phi ⊆ SigA := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      have hphi_eq : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dif_pos hy
      rw [hphi_eq]
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_mem : imin ∈ Spos := Finset.min'_mem Spos (hpos_Fh y hy)
      have hy_imin_pos : 0 < y imin := (Finset.mem_filter.mp himin_mem).2
      have hy_sum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ imin, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have h1 : (∑ j : Fin d, Function.update y imin 0 j) + y imin = ∑ j : Fin d, y j := by
          have ha := Finset.add_sum_erase Finset.univ (Function.update y imin 0)
            (Finset.mem_univ imin)
          have hb := Finset.add_sum_erase Finset.univ y (Finset.mem_univ imin)
          simp only [Function.update_self, zero_add] at ha
          have hcongr : ∑ j ∈ Finset.univ.erase imin, Function.update y imin 0 j =
              ∑ j ∈ Finset.univ.erase imin, y j :=
            Finset.sum_congr rfl (fun j hj =>
              Function.update_of_ne (Finset.ne_of_mem_erase hj) 0 y)
          omega
        change ∑ j : Fin d, Function.update y imin 0 j ≤ h - 1
        omega
      · simp
    have hphi_inj : Set.InjOn phi (Fh : Set (Fin d → ℕ)) := by
      intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ Fh := hy1
      have hy2' : y2 ∈ Fh := hy2
      have hp1 : phi y1 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1'),
           Function.update y1 ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')) 0) :=
        dif_pos hy1'
      have hp2 : phi y2 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2'),
           Function.update y2 ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2')) 0) :=
        dif_pos hy2'
      rw [hp1, hp2] at heq
      let i := (Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')
      have himin_eq : i = (Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2') :=
        congrArg Prod.fst heq
      have hupd_eq : Function.update y1 i 0 = Function.update y2 i 0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        rwa [← himin_eq] at hsnd
      have hother : ∀ j : Fin d, j ≠ i → y1 j = y2 j := by
        intro j hji
        have := congrFun hupd_eq j
        rwa [Function.update_of_ne hji, Function.update_of_ne hji] at this
      have hsum1 : ∑ j : Fin d, y1 j = h := (Finset.mem_filter.mp hy1').2
      have hsum2 : ∑ j : Fin d, y2 j = h := (Finset.mem_filter.mp hy2').2
      have hyi_eq : y1 i = y2 i := by
        have ha := Finset.add_sum_erase Finset.univ y1 (Finset.mem_univ i)
        have hb := Finset.add_sum_erase Finset.univ y2 (Finset.mem_univ i)
        have hcongr : ∑ j ∈ Finset.univ.erase i, y1 j = ∑ j ∈ Finset.univ.erase i, y2 j :=
          Finset.sum_congr rfl (fun j hj => hother j (Finset.ne_of_mem_erase hj))
        omega
      funext j
      by_cases hji : j = i
      · subst hji; exact hyi_eq
      · exact hother j hji
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, hd⟩
    have hi0_lt_i1 : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hi0_ne_i1 : i1 ≠ i0 := ne_of_gt hi0_lt_i1
    let pstar : Fin d × (Fin d → ℕ) := (i1, unitVec i0)
    have hpstar_mem : pstar ∈ SigA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i1, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have hsum1 : ∑ j : Fin d, unitVec i0 j = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hj; simp [unitVec_ne hj]
          · intro ha; exact False.elim (ha (Finset.mem_univ i0))
        dsimp only [pstar]; omega
      · exact unitVec_ne hi0_ne_i1
    have hpstar_not : pstar ∉ Fh.image phi := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
      have hp : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dif_pos hy
      rw [hp] at heq
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_eq : imin = i1 := congrArg Prod.fst heq
      have hupd_eq : Function.update y i1 0 = unitVec i0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only [pstar] at hsnd
        change Function.update y imin 0 = unitVec i0 at hsnd
        rwa [himin_eq] at hsnd
      have hy0 : y i0 = 1 := by
        have := congrFun hupd_eq i0
        rw [Function.update_of_ne hi0_ne_i1.symm, unitVec_self] at this
        exact this
      have hi0_Spos : i0 ∈ Spos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by omega⟩
      have hmin_le : imin ≤ i0 := Finset.min'_le Spos i0 hi0_Spos
      rw [himin_eq] at hmin_le
      exact not_le_of_gt hi0_lt_i1 hmin_le
    have hssub : Fh.image phi ⊂ SigA :=
      Finset.ssubset_iff_of_subset hphi_maps |>.mpr ⟨pstar, hpstar_mem, hpstar_not⟩
    calc Fh.card = (Fh.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ < SigA.card := Finset.card_lt_card hssub
  have hD_ge : S0.card + SigA.card ≤ (signedSimplexTest d h).card := by
    calc S0.card + SigA.card
        = D0.card + D1.card := by rw [hD0_card, hD1_card]
      _ = (D0 ∪ D1).card := (Finset.card_union_of_disjoint hdisj_D).symm
      _ ≤ (signedSimplexTest d h).card := Finset.card_le_card hD_sub
  omega

/-- **Lemma 2** (Simplex residue obstruction):
For `d ≥ 2` and `h ≥ 2`, the discrete simplex `P_h = simplex d h` cannot be a system of
distinct representatives for an additive group `G` of order `|P_h|` under an additive
map from `ℤ^d`. -/
theorem simplex_not_residue_sdr {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = (simplex d h).card)
    (φ : (Fin d → ℤ) →+ G) :
    ¬ Set.InjOn (fun x : Fin d → ℕ => φ (fun i => (x i : ℤ)))
        (simplex d h : Set (Fin d → ℕ)) := by
  intro hinj
  let D := signedSimplexTest d h
  have hlt : (Finset.univ : Finset G).card < D.card := by
    rw [Finset.card_univ, hG]
    exact card_simplex_lt_signedSimplexTest hd hh
  have hnot_injD : ¬ Set.InjOn φ (D : Set (Fin d → ℤ)) := by
    intro hinjD
    have hle : D.card ≤ (Finset.univ : Finset G).card := by
      rw [← Finset.card_image_of_injOn hinjD]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  unfold Set.InjOn at hnot_injD
  push Not at hnot_injD
  rcases hnot_injD with ⟨z1, hz1, z2, hz2, hphi_eq, hzne⟩
  have hz1' := (Finset.mem_filter.mp hz1).2
  have hz2' := (Finset.mem_filter.mp hz2).2
  let u1 : Fin d → ℕ := fun i => Int.toNat (z1 i - z2 i)
  let u2 : Fin d → ℕ := fun i => Int.toNat (z2 i - z1 i)
  have hu1_mem : u1 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z1 i - z2 i)
        ≤ ∑ i : Fin d, (Int.toNat (z1 i) + Int.toNat (-z2 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z1 i) (z2 i))
      _ = (∑ i : Fin d, Int.toNat (z1 i)) + ∑ i : Fin d, Int.toNat (-z2 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz1'.1 hz2'.2
      _ = h := by omega
  have hu2_mem : u2 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z2 i - z1 i)
        ≤ ∑ i : Fin d, (Int.toNat (z2 i) + Int.toNat (-z1 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z2 i) (z1 i))
      _ = (∑ i : Fin d, Int.toNat (z2 i)) + ∑ i : Fin d, Int.toNat (-z1 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz2'.1 hz1'.2
      _ = h := by omega
  have hdiff_eq : (fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ)) = z1 - z2 := by
    funext i
    simp only [Pi.sub_apply, u1, u2]
    have hneg : -(z1 i - z2 i) = z2 i - z1 i := by ring
    rw [← hneg]
    exact int_eq_toNat_sub_toNat_neg (z1 i - z2 i)
  have hphi_u : φ (fun i => (u1 i : ℤ)) = φ (fun i => (u2 i : ℤ)) := by
    have hsub0 : φ ((fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ))) = 0 := by
      rw [hdiff_eq, map_sub, hphi_eq, sub_self]
    rwa [map_sub, sub_eq_zero] at hsub0
  have hu_eq : u1 = u2 := hinj hu1_mem hu2_mem hphi_u
  apply hzne
  funext i
  have h0 : (u1 i : ℤ) - (u2 i : ℤ) = 0 := by rw [hu_eq, sub_self]
  have hi := congrFun hdiff_eq i
  simp only [Pi.sub_apply] at hi
  linarith

/-- For `d ≥ 2` and `m(S) > d + 1`, Zhai's Apéry downset `B` differs from every `P_h`. -/
theorem aperyDownset_ne_simplex (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (hd : 2 ≤ d) (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (h : ℕ) :
    aperyDownset S hS g hg_closure hg_pos ≠ simplex d h := by
  intro heq
  set m := multiplicity S hS
  have hcard : (simplex d h).card = m := by
    rw [← heq, card_aperyDownset]
  rcases h with _ | _ | h'
  · rw [card_simplex_zero] at hcard; omega
  · rw [card_simplex_one] at hcard; omega
  · have hh2 : 2 ≤ h' + 2 := by omega
    have : NeZero m := ⟨by omega⟩
    let φ : (Fin d → ℤ) →+ ZMod m :=
      { toFun := fun z => ∑ i : Fin d, (g i : ZMod m) * (z i : ZMod m)
        map_zero' := by simp
        map_add' := fun z1 z2 => by
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
    have hnot := simplex_not_residue_sdr hd hh2 (G := ZMod m)
      (by rw [ZMod.card, hcard]) φ
    apply hnot
    rw [← heq]
    intro x1 hx1 x2 hx2 hphi
    dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hphi
    have hcast : ∀ x : Fin d → ℕ,
        (∑ i : Fin d, (g i : ZMod m) * ((x i : ℤ) : ZMod m)) =
          ((weightN g x : ℕ) : ZMod m) := by
      intro x
      unfold weightN
      push_cast
      rfl
    rw [hcast x1, hcast x2] at hphi
    have hmod : weightN g x1 % m = weightN g x2 % m := by
      have h1 := (ZMod.natCast_eq_natCast_iff (weightN g x1) (weightN g x2) m).mp hphi
      exact h1
    exact aperyDownset_residue_injOn S hS g hg_closure hg_pos hx1 hx2 hmod

/-- Helper extracting an injective enumeration `g : Fin d → ℕ` of `(minGens S hS).erase m(S)`
whenever `embeddingDim S hS = d + 1`. -/
theorem exists_nonMultiplicity_gen_enum (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (he : embeddingDim S hS = d + 1) :
    ∃ g : Fin d → ℕ,
      Function.Injective g ∧
      (∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS)) ∧
      AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S := by
  set m := multiplicity S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have hcard : ((minGens S hS).erase m).card = d := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = d
    omega
  let eqv : Fin d ≃ {x // x ∈ (minGens S hS).erase m} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let g : Fin d → ℕ := fun i => (eqv i).1
  have hg_inj : Function.Injective g := fun i1 i2 h12 => eqv.injective (Subtype.ext h12)
  have hg_mem : ∀ i : Fin d, g i ∈ (minGens S hS).erase m := fun i => (eqv i).2
  have hset_eq : insert m (Set.range g) = (minGens S hS : Set ℕ) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hm_mem
      · exact Finset.mem_of_mem_erase (hg_mem i)
    · intro hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · right
        have hxe : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        refine ⟨eqv.symm ⟨x, hxe⟩, ?_⟩
        dsimp only [g]
        simp
  refine ⟨g, hg_inj, hg_mem, ?_⟩
  rw [hset_eq]
  exact closure_minGens S hS
/-- Dimension `d >= 3` deficit bound: for `d = e(S) - 1 >= 3` and `m(S) > e(S)`, `eta >= 1 / m(S)`. -/
theorem apery_eta_ge_one_div_multiplicity (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {d : ℕ} (hd : 3 ≤ d)
    (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) :
    let hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    let m := multiplicity S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    (1 : ℝ) / (m : ℝ) ≤ H / ((m : ℝ) * (β : ℝ)) := by
  intro hg_pos m β B H
  have hc_pos : 0 < conductor S hS := by
    by_contra hc0
    have hc0' : conductor S hS = 0 := by omega
    have hm1 := (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hβ_eq : β = conductor S hS + m - 1 := maxApery_eq S hS hc_pos
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ub : ∀ x ∈ B, weightR (fun i => (g i : ℝ)) x ≤ (β : ℝ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
        (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
      unfold weightR weightN; push_cast; rfl
    rw [hw, weightN_aperyLexVec]
    exact_mod_cast apery_le_maxApery S hS (Finset.mem_range.mp hr)
  have hH_lb : (β : ℝ) ≤ H :=
    weighted_downset_defect_ge_max hd B
      (aperyDownset_isDownset S hS g hg_closure hg_pos)
      (unitVec_mem_aperyDownset S hS g hg_closure hg_min hg_inj)
      (fun i => (g i : ℝ)) (fun i => Nat.cast_pos.mpr (hg_pos i))
      (β : ℝ) hB_ub (aperyDownset_ne_simplex S hS (by omega) hm_gt g hg_closure hg_pos)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem wilf_of_conductor_ge_halved_quadratic_threshold (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he4 : 4 ≤ embeddingDim S hS)
    (hcond : multiplicity S hS * (embeddingDim S hS - 2) * (multiplicity S hS - 1) + 2 <
      2 * conductor S hS + 4 * multiplicity S hS) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  set m := multiplicity S hS
  set e := embeddingDim S hS
  set c := conductor S hS
  set n := leftCount S hS
  have he_le_m : e ≤ m := embeddingDim_le_multiplicity S hS
  rcases eq_or_lt_of_le he_le_m with hme | hm_gt
  · exact wilf_of_multiplicity_eq_embeddingDim S hS hme.symm
  · let d := e - 1
    have hd : 3 ≤ d := by omega
    have he_eq : e = d + 1 := by omega
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc0' : c = 0 := by omega
      have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
      omega
    rcases exists_nonMultiplicity_gen_enum S hS he_eq with ⟨g, hg_inj, hg_min, hg_cl⟩
    have hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    have heta := apery_eta_ge_one_div_multiplicity S hS hd (by omega)
      g hg_cl hg_min hg_inj
    have hid := (wilf_surplus_and_leftCount_identities S hS hc_pos he_eq g hg_cl hg_pos).1
    set β := maxApery S hS
    have hβ_eq : β = c + m - 1 := maxApery_eq S hS hc_pos
    have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ_eta : (β : ℝ) / (m : ℝ) ≤
        (β : ℝ) * (unnormDefectR (aperyDownset S hS g hg_cl hg_pos)
          (fun i => (g i : ℝ)) (β : ℝ) / ((m : ℝ) * (β : ℝ))) := by
      have := mul_le_mul_of_nonneg_left heta (le_of_lt hβ_pos)
      linarith [show (β : ℝ) * ((1 : ℝ) / (m : ℝ)) = (β : ℝ) / (m : ℝ) by ring]
    have hcondR : (m : ℝ) * ((e : ℝ) - 2) * ((m : ℝ) - 1) < 2 * (β : ℝ) + 2 * (m : ℝ) := by
      have hnat2 : m * (e - 2) * (m - 1) < 2 * β + 2 * m := by omega
      have hcast : ((m * (e - 2) * (m - 1) : ℕ) : ℝ) < ((2 * β + 2 * m : ℕ) : ℝ) := by
        exact_mod_cast hnat2
      have he2 : 2 ≤ e := by omega
      have hm1 : 1 ≤ m := by omega
      push_cast [Nat.cast_sub he2, Nat.cast_sub hm1] at hcast
      exact hcast
    have hdiv : ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 < (β : ℝ) / (m : ℝ) + 1 := by
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hm_pos]
      have halg : 2 * ((((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 - 1) * (m : ℝ)) =
          (m : ℝ) * ((e : ℝ) - 2) * ((m : ℝ) - 1) - 2 * (m : ℝ) := by ring
      linarith only [hcondR, halg]
    have hcast_le : (c : ℝ) < ((e * n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [hid, hβ_eta, hdiv]
    have hnat : c < e * n + 1 := by exact_mod_cast hcast_le
    exact Nat.le_of_lt_succ hnat
theorem isNumericalSemigroup_of_addSubmonoid (S : AddSubmonoid ℕ)
    (hS : AddSubmonoid.IsNumericalSemigroup S) : IsNumericalSemigroup S := by
  simpa [IsNumericalSemigroup, AddSubmonoid.IsNumericalSemigroup, Set.compl_eq_univ_sdiff] using hS

theorem conductor_eq_addSubmonoid (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    conductor S hS = S.conductor := by
  apply le_antisymm
  · have hne : {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S}.Nonempty :=
      ⟨conductor S hS, fun x hx => mem_of_conductor_le S hS hx⟩
    have hmem : ∀ x : ℕ, S.conductor ≤ x → x ∈ S := Nat.sInf_mem hne
    exact conductor_le_of_forall_mem S hS hmem
  · exact Nat.sInf_le (fun x hx => mem_of_conductor_le S hS hx)

theorem leftCount_eq_sporadicCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    leftCount S hS = WilfNumericalSemigroupConjecture.sporadicCount S := by
  unfold leftCount leftElements WilfNumericalSemigroupConjecture.sporadicCount
  rw [conductor_eq_addSubmonoid S hS]

theorem multiplicity_eq_sInf (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS = sInf {x : ℕ | 0 < x ∧ x ∈ S} := by
  apply le_antisymm
  · have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty :=
      ⟨multiplicity S hS, multiplicity_pos S hS, multiplicity_mem S hS⟩
    have hmem : 0 < sInf {x : ℕ | 0 < x ∧ x ∈ S} ∧ sInf {x : ℕ | 0 < x ∧ x ∈ S} ∈ S :=
      Nat.sInf_mem hne
    exact multiplicity_le_of_pos_mem S hS hmem.1 hmem.2
  · exact Nat.sInf_le ⟨multiplicity_pos S hS, multiplicity_mem S hS⟩

theorem embeddingDim_eq_addSubmonoid (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    embeddingDim S hS = S.embeddingDim := by
  have hset : (minGens S hS : Set ℕ) =
      {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b} := by
    ext x
    simp only [Finset.mem_coe, mem_minGens_iff, IsMinimalGen, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hxS, hmin⟩
      refine ⟨hx0, hxS, ?_⟩
      rintro ⟨a, b, ha0, hb0, haS, hbS, hsum⟩
      exact hmin a b haS hbS ha0 hb0 hsum
    · rintro ⟨hx0, hxS, hmin⟩
      refine ⟨hx0, hxS, ?_⟩
      intro a b haS hbS ha0 hb0 hsum
      exact hmin ⟨a, b, ha0, hb0, haS, hbS, hsum⟩
  unfold embeddingDim AddSubmonoid.embeddingDim
  rw [← hset, Set.ncard_coe_finset]

end WilfKunzTail

end OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1.WilfKunzTail in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro S hS m e he4 _ hcond
  have hS' := isNumericalSemigroup_of_addSubmonoid S hS
  have he' := embeddingDim_eq_addSubmonoid S hS'
  have hm' := multiplicity_eq_sInf S hS'
  have hc' := conductor_eq_addSubmonoid S hS'
  have hn' := leftCount_eq_sporadicCount S hS'
  change S.conductor ≤ S.embeddingDim * WilfNumericalSemigroupConjecture.sporadicCount S
  rw [← he', ← hn', ← hc']
  apply wilf_of_conductor_ge_halved_quadratic_threshold S hS'
  · rw [he']; exact he4
  · rw [he', hm', hc']; exact hcond
