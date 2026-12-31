import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3
namespace SammartanoWilf

open AddSubmonoid WilfNumericalSemigroupConjecture

open scoped Classical

/-- The data used throughout: the multiplicity `m` and the conductor `c`. -/
structure Setup (S : AddSubmonoid ℕ) (m c : ℕ) : Prop where
  mpos : 0 < m
  mmem : m ∈ S
  mmin : ∀ x, 0 < x → x ∈ S → m ≤ x
  cpos : 0 < c
  cmem : ∀ y, c ≤ y → y ∈ S

variable {S : AddSubmonoid ℕ} {m c : ℕ}

lemma mul_mem' (hm : m ∈ S) (k : ℕ) : k * m ∈ S := by
  simpa [smul_eq_mul] using S.nsmul_mem hm k

lemma add_mul_mem' (hm : m ∈ S) {v : ℕ} (hv : v ∈ S) (k : ℕ) : v + k * m ∈ S :=
  S.add_mem hv (mul_mem' hm k)

/-- `w` lies in the Apéry set of `S` with respect to `m`. -/
def IsAp (S : AddSubmonoid ℕ) (m w : ℕ) : Prop := w ∈ S ∧ ¬ (m ≤ w ∧ w - m ∈ S)

lemma IsAp.lt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) : w < c + m := by
  by_contra h
  exact hw.2 ⟨by omega, H.cmem _ (by omega)⟩

lemma IsAp.gt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) (hw0 : w ≠ 0) : m < w := by
  have h := H.mmin w (Nat.pos_of_ne_zero hw0) hw.1
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact h
  · exact (hw.2 ⟨h.le, by rw [← h, Nat.sub_self]; exact S.zero_mem⟩).elim

lemma isAp_zero (H : Setup S m c) : IsAp S m 0 :=
  ⟨S.zero_mem, fun h => by have := h.1; have := H.mpos; omega⟩

lemma ap_false_of_lt (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (hlt : v < w) (h : v % m = w % m) : False := by
  obtain ⟨k, hk⟩ : m ∣ w - v := (Nat.modEq_iff_dvd' hlt.le).1 h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : m * (j + 1) = j * m + m := by ring
  apply hw.2
  refine ⟨by omega, ?_⟩
  have e2 : w - m = v + j * m := by omega
  rw [e2]
  exact add_mul_mem' H.mmem hv.1 _

lemma ap_eq_of_mod_eq (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (h : v % m = w % m) : v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · exact (ap_false_of_lt H hv hw hlt h).elim
  · exact heq
  · exact (ap_false_of_lt H hw hv hgt h.symm).elim

lemma ap_exists (H : Setup S m c) {r : ℕ} (hr : r < m) : ∃ w, IsAp S m w ∧ w % m = r := by
  have hex : ∃ x, x ∈ S ∧ x % m = r := by
    refine ⟨r + c * m, H.cmem _ ?_, ?_⟩
    · have : c ≤ c * m := by nlinarith [H.mpos]
      omega
    · rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, ?_⟩, (Nat.find_spec hex).2⟩
  rintro ⟨hle, hmem⟩
  have hmod : (Nat.find hex - m) % m = r := by
    have e : Nat.find hex = (Nat.find hex - m) + m := by omega
    have h2 := (Nat.find_spec hex).2
    rw [e, Nat.add_mod_right] at h2
    exact h2
  have h3 := Nat.find_min' hex ⟨hmem, hmod⟩
  have := H.mpos
  omega

/-- The Apéry set, as a finset. -/
noncomputable def apSet (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (IsAp S m)

lemma mem_apSet (H : Setup S m c) {w : ℕ} : w ∈ apSet S m c ↔ IsAp S m w := by
  unfold apSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.lt H, h⟩⟩

lemma card_apSet (H : Setup S m c) : (apSet S m c).card = m := by
  have himg : (apSet S m c).image (· % m) = Finset.range m := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨w, -, rfl⟩
      exact Nat.mod_lt _ H.mpos
    · intro hr
      obtain ⟨w, hw, hwr⟩ := ap_exists H hr
      exact ⟨w, (mem_apSet H).2 hw, hwr⟩
  have hinj : Set.InjOn (· % m) (apSet S m c : Set ℕ) := by
    intro v hv w hw h
    exact ap_eq_of_mod_eq H ((mem_apSet H).1 (Finset.mem_coe.1 hv))
      ((mem_apSet H).1 (Finset.mem_coe.1 hw)) h
  calc (apSet S m c).card = ((apSet S m c).image (· % m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = m := by rw [himg, Finset.card_range]

/-- The nonzero Apéry elements. -/
noncomputable def A0 (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ := (apSet S m c).erase 0

lemma mem_A0 (H : Setup S m c) {w : ℕ} : w ∈ A0 S m c ↔ IsAp S m w ∧ w ≠ 0 := by
  unfold A0
  rw [Finset.mem_erase, mem_apSet H]
  tauto

lemma card_A0 (H : Setup S m c) : (A0 S m c).card + 1 = m := by
  unfold A0
  rw [Finset.card_erase_of_mem ((mem_apSet H).2 (isAp_zero H)), card_apSet H]
  have := H.mpos
  omega

lemma A0_gt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : m < w :=
  ((mem_A0 H).1 hw).1.gt H ((mem_A0 H).1 hw).2

lemma A0_lt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w < c + m :=
  ((mem_A0 H).1 hw).1.lt H

lemma A0_mem (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w ∈ S :=
  ((mem_A0 H).1 hw).1.1

lemma A0_mod_ne_zero (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w % m ≠ 0 := by
  intro h
  have := ap_eq_of_mod_eq H ((mem_A0 H).1 hw).1 (isAp_zero H) (by rw [h, Nat.zero_mod])
  exact ((mem_A0 H).1 hw).2 this

lemma A0_mod_inj (H : Setup S m c) {v w : ℕ} (hv : v ∈ A0 S m c) (hw : w ∈ A0 S m c)
    (h : v % m = w % m) : v = w :=
  ap_eq_of_mod_eq H ((mem_A0 H).1 hv).1 ((mem_A0 H).1 hw).1 h

/-- The minimal generators (atoms), exactly the set counted by `embeddingDim`. -/
def atomSet (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}

noncomputable def Gf (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (· ∈ atomSet S)

lemma atom_lt (H : Setup S m c) {x : ℕ} (hx : x ∈ atomSet S) : x < c + m := by
  simp only [atomSet, Set.mem_ofPred_eq] at hx
  by_contra h
  have := H.cpos
  exact hx.2.2 ⟨m, x - m, H.mpos, by omega, H.mmem, H.cmem _ (by omega), by omega⟩

lemma embeddingDim_eq (H : Setup S m c) : S.embeddingDim = (Gf S m c).card := by
  have hset : ((Gf S m c : Finset ℕ) : Set ℕ) = atomSet S := by
    ext x
    rw [Finset.mem_coe]
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨atom_lt H h, h⟩⟩
  show (atomSet S).ncard = _
  rw [← hset, Set.ncard_coe_finset]

lemma m_mem_Gf (H : Setup S m c) : m ∈ Gf S m c := by
  unfold Gf
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := H.cpos; omega, ?_⟩
  simp only [atomSet, Set.mem_ofPred_eq]
  refine ⟨H.mpos, H.mmem, ?_⟩
  rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
  have := H.mmin a ha haS
  have := H.mmin b hb hbS
  omega

lemma Gf_erase_sub (H : Setup S m c) : (Gf S m c).erase m ⊆ A0 S m c := by
  intro x hx
  rw [Finset.mem_erase] at hx
  obtain ⟨hxm, hx⟩ := hx
  unfold Gf at hx
  rw [Finset.mem_filter] at hx
  have hat := hx.2
  simp only [atomSet, Set.mem_ofPred_eq] at hat
  obtain ⟨hx0, hxS, hxa⟩ := hat
  rw [mem_A0 H]
  refine ⟨⟨hxS, ?_⟩, by omega⟩
  rintro ⟨hle, hmem⟩
  exact hxa ⟨m, x - m, H.mpos, by omega, H.mmem, hmem, by omega⟩

/-- The nonzero Apéry elements that are not minimal generators. -/
noncomputable def NA (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  A0 S m c \ (Gf S m c).erase m

lemma NA_sub {x : ℕ} (hx : x ∈ NA S m c) : x ∈ A0 S m c := by
  unfold NA at hx
  exact (Finset.mem_sdiff.1 hx).1

lemma card_NA (H : Setup S m c) : (NA S m c).card + S.embeddingDim = m := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Gf_erase_sub H)
  have h2 := Finset.card_erase_of_mem (m_mem_Gf H)
  have h3 := card_A0 H
  have h4 : 1 ≤ (Gf S m c).card := Finset.card_pos.2 ⟨m, m_mem_Gf H⟩
  rw [embeddingDim_eq H]
  unfold NA
  omega

lemma NA_decomp (H : Setup S m c) {v : ℕ} (hv : v ∈ NA S m c) :
    ∃ a b, a ∈ A0 S m c ∧ b ∈ A0 S m c ∧ v = a + b := by
  have hvA := NA_sub hv
  unfold NA at hv
  have hvG := (Finset.mem_sdiff.1 hv).2
  have hvA' := (mem_A0 H).1 hvA
  have hvm : v ≠ m := by
    intro h
    rw [h] at hvA'
    exact hvA'.1.2 ⟨le_rfl, by rw [Nat.sub_self]; exact S.zero_mem⟩
  have hnot : v ∉ atomSet S := by
    intro hat
    apply hvG
    rw [Finset.mem_erase]
    refine ⟨hvm, ?_⟩
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hvA'.1.lt H, hat⟩
  simp only [atomSet, Set.mem_ofPred_eq, not_and, not_not] at hnot
  obtain ⟨a, b, ha, hb, haS, hbS, hab⟩ := hnot (Nat.pos_of_ne_zero hvA'.2) hvA'.1.1
  refine ⟨a, b, ?_, ?_, hab⟩
  · rw [mem_A0 H]
    refine ⟨⟨haS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem hmem hbS
    rwa [show a - m + b = v - m by omega] at this
  · rw [mem_A0 H]
    refine ⟨⟨hbS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem haS hmem
    rwa [show a + (b - m) = v - m by omega] at this

/-- Every non-generator nonzero Apéry element is a sum of two nonzero Apéry elements; so a set
`T` containing every such sum below `c + m` bounds the number of non-generators. -/
lemma card_NA_le (H : Setup S m c) (T : Finset ℕ)
    (hT : ∀ a b, a ∈ A0 S m c → b ∈ A0 S m c → a + b < c + m → a + b ∈ T) :
    (NA S m c).card ≤ T.card := by
  apply Finset.card_le_card
  intro v hv
  have hvA := NA_sub hv
  obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
  exact hT a b ha hb (A0_lt H hvA)

end SammartanoWilf
namespace EliahouWilf

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- An Apéry element is at most every element of `S` in its class. -/
lemma ap_le_of_mem (H : Setup S m c) {v w : ℕ} (hv : v ∈ S) (hw : IsAp S m w)
    (h : v % m = w % m) : w ≤ v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ : m ∣ w - v := (Nat.modEq_iff_dvd' hlt.le).1 h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk
      omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : m * (j + 1) = j * m + m := by ring
  apply hw.2
  refine ⟨by omega, ?_⟩
  have e2 : w - m = v + j * m := by omega
  rw [e2]
  exact add_mul_mem' H.mmem hv _

/-- The depth `δ(x)`: for `x < c + m`, the unique `d` with `x + d m ∈ [c, c + m)`. -/
def dep (m c x : ℕ) : ℕ := (c + m - 1 - x) / m

/-- The depth `q = ⌈c / m⌉` of the semigroup. -/
def qq (m c : ℕ) : ℕ := (c + m - 1) / m

lemma dep_zero : dep m c 0 = qq m c := by simp [dep, qq]

lemma dep_upper (x : ℕ) : dep m c x * m ≤ c + m - 1 - x := Nat.div_mul_le_self _ _

lemma dep_lower (hm : 0 < m) (x : ℕ) : c + m - 1 - x < dep m c x * m + m :=
  Nat.lt_div_mul_add hm

lemma qq_upper : qq m c * m ≤ c + m - 1 := Nat.div_mul_le_self _ _

lemma qq_lower (hm : 0 < m) : c + m - 1 < qq m c * m + m := Nat.lt_div_mul_add hm

lemma dep_spec (hm : 0 < m) {x : ℕ} (hx : x < c + m) :
    c ≤ x + dep m c x * m ∧ x + dep m c x * m < c + m := by
  have h1 := dep_upper (m := m) (c := c) x
  have h2 := dep_lower (c := c) hm x
  constructor <;> omega

/-- For `x < c + m`: `x + j m < c` iff `j < δ(x)`. -/
lemma lt_c_iff (hm : 0 < m) {x j : ℕ} (hx : x < c + m) : x + j * m < c ↔ j < dep m c x := by
  have h1 := dep_upper (m := m) (c := c) x
  have h2 := dep_lower (c := c) hm x
  constructor
  · intro h
    by_contra hj
    push Not at hj
    have : dep m c x * m ≤ j * m := Nat.mul_le_mul_right _ hj
    omega
  · intro hj
    have : (j + 1) * m ≤ dep m c x * m := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Eliahou, Proposition 2.9: `|L| = Σ_{w ∈ Ap} δ(w)`, i.e. `q + τ(X)`. -/
lemma card_L (H : Setup S m S.conductor) :
    sporadicCount S = ∑ w ∈ apSet S m S.conductor, dep m S.conductor w := by
  set c := S.conductor with hc
  have hm := H.mpos
  let F : ℕ → Finset ℕ := fun w => (Finset.range (dep m c w)).image (fun j => w + j * m)
  have hcard : sporadicCount S = ((apSet S m c).biUnion F).card := by
    unfold sporadicCount
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxc, hxS⟩
      obtain ⟨w, hw, hwr⟩ := ap_exists H (Nat.mod_lt x hm)
      have hwx : w ≤ x := ap_le_of_mem H hxS hw hwr.symm
      obtain ⟨j, hj⟩ : m ∣ x - w := (Nat.modEq_iff_dvd' hwx).1 hwr
      have hxe : x = w + j * m := by rw [Nat.mul_comm] at hj; omega
      refine ⟨w, (mem_apSet H).2 hw, ?_⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_range.2 ((lt_c_iff hm (hw.lt H)).1 (hxe ▸ hxc)), hxe.symm⟩
    · rintro ⟨w, hw, hx⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hw' := (mem_apSet H).1 hw
      exact ⟨(lt_c_iff hm (hw'.lt H)).2 (Finset.mem_range.1 hj), add_mul_mem' H.mmem hw'.1 j⟩
  rw [hcard, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro w _
    exact (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right hm
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  · intro a ha b hb hab
    try rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxa
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hxb
    apply hab
    apply ap_eq_of_mod_eq H ((mem_apSet H).1 ha) ((mem_apSet H).1 hb)
    have h1 := Nat.add_mul_mod_self_right a i m
    have h2 := Nat.add_mul_mod_self_right b j m
    rw [hj] at h2
    omega

/-- Eliahou, (7): for an edge `x + y ∈ X`, `δ(x) + δ(y) + 1 ≥ q + δ(x + y)`, and without the `+ 1`
when `c = q m`. -/
lemma edge_ineq (hm : 0 < m) {x y : ℕ} (hxy : x + y < c + m) (hcx : c ≤ x + dep m c x * m)
    (hcy : c ≤ y + dep m c y * m) :
    qq m c + dep m c (x + y) ≤ dep m c x + dep m c y + 1 ∧
      (qq m c * m = c → qq m c + dep m c (x + y) ≤ dep m c x + dep m c y) := by
  have h3 := dep_upper (m := m) (c := c) (x + y)
  have hq1 := qq_upper (m := m) (c := c)
  have hq2 := qq_lower (c := c) hm
  have key : c + dep m c (x + y) * m + 1 ≤ dep m c x * m + dep m c y * m + m := by omega
  constructor
  · have h : (qq m c + dep m c (x + y)) * m < (dep m c x + dep m c y + 2) * m := by
      simp only [Nat.add_mul]
      omega
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  · intro hc
    have h : (qq m c + dep m c (x + y)) * m < (dep m c x + dep m c y + 1) * m := by
      simp only [Nat.add_mul]
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

end EliahouWilf


namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- `ρ = q m − c`, so that `c = q m − ρ`. -/
def rho (m c : ℕ) : ℕ := qq m c * m - c

lemma c_le_qm (hm : 0 < m) : c ≤ qq m c * m := by
  have := qq_lower (c := c) hm
  omega

lemma rho_lt (hm : 0 < m) : rho m c < m := by
  unfold rho
  have := qq_upper (m := m) (c := c)
  omega

lemma A0_dep_spec (H : Setup S m c) {x : ℕ} (hx : x ∈ A0 S m c) :
    c ≤ x + dep m c x * m ∧ x + dep m c x * m < c + m :=
  dep_spec H.mpos (A0_lt H hx)

/-- A summand of an element of `X` lies below the conductor. -/
lemma vertex_lt (H : Setup S m c) {x y : ℕ} (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    x < c := by
  have h1 := A0_lt H hxy
  have h2 := A0_gt H hy
  omega

lemma one_le_dep (hm : 0 < m) {x : ℕ} (hx : x < c) : 1 ≤ dep m c x := by
  have h := (lt_c_iff (c := c) hm (x := x) (j := 0) (by omega)).1 (by simpa using hx)
  omega

/-- Eliahou, Lemma 28: an edge `x + y ∈ X` has `q ≤ δ x + δ y + 1`. -/
lemma edge_bound (H : Setup S m c) {x y : ℕ} (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c)
    (hxy : x + y ∈ A0 S m c) : qq m c ≤ dep m c x + dep m c y + 1 := by
  have := (edge_ineq H.mpos (A0_lt H hxy) (A0_dep_spec H hx).1 (A0_dep_spec H hy).1).1
  omega

/-- A weak edge (`δ x + δ y + 1 = q`) has its weight in the window `[c + m − ρ, c + m)`. -/
lemma weak_window (H : Setup S m c) {x y : ℕ} (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c)
    (hw : dep m c x + dep m c y + 1 = qq m c) : c + m - rho m c ≤ x + y := by
  have h1 := (A0_dep_spec H hx).1
  have h2 := (A0_dep_spec H hy).1
  have hq := c_le_qm (c := c) H.mpos
  have e1 : dep m c x * m + dep m c y * m + m = qq m c * m := by
    rw [← hw, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  unfold rho
  omega

/-- Eliahou, Proposition 33: at most `ρ` elements of `X` lie in the window `[c + m − ρ, c + m)`. -/
lemma card_window_le (H : Setup S m c) (T : Finset ℕ) (hT : T ⊆ A0 S m c)
    (hw : ∀ z ∈ T, c + m - rho m c ≤ z) : T.card ≤ rho m c := by
  calc T.card ≤ (Finset.range (rho m c)).card := by
        apply Finset.card_le_card_of_injOn (fun z => z - (c + m - rho m c))
        · intro z hz
          rw [Finset.mem_coe] at hz
          rw [Finset.mem_coe, Finset.mem_range]
          show z - (c + m - rho m c) < rho m c
          have := A0_lt H (hT hz)
          have := hw z hz
          have := rho_lt (c := c) H.mpos
          omega
        · intro a ha b hb hab
          rw [Finset.mem_coe] at ha hb
          have := hw a ha
          have := hw b hb
          simp only at hab
          have := rho_lt (c := c) H.mpos
          omega
    _ = rho m c := Finset.card_range _

lemma sporadic_eq (H : Setup S m S.conductor) :
    sporadicCount S = qq m S.conductor + ∑ x ∈ A0 S m S.conductor, dep m S.conductor x := by
  rw [card_L H]
  have h0 : (0 : ℕ) ∈ apSet S m S.conductor := (mem_apSet H).2 (isAp_zero H)
  rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase _ _), dep_zero]
  rfl

/-- Wilf's inequality follows from `q |X ∩ D| ≤ e τ(X) + ρ`. -/
lemma wilf_of_W (H : Setup S m S.conductor)
    (hW : qq m S.conductor * (NA S m S.conductor).card ≤
      S.embeddingDim * (∑ x ∈ A0 S m S.conductor, dep m S.conductor x) + rho m S.conductor) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  rw [sporadic_eq H]
  have hNA := card_NA H
  have hq := c_le_qm (c := S.conductor) H.mpos
  unfold rho at hW
  have h1 : qq m S.conductor * m = qq m S.conductor * (NA S m S.conductor).card +
      qq m S.conductor * S.embeddingDim := by
    rw [← Nat.mul_add, hNA]
  have h2 : S.embeddingDim * (qq m S.conductor + ∑ x ∈ A0 S m S.conductor, dep m S.conductor x)
      = S.embeddingDim * qq m S.conductor +
        S.embeddingDim * ∑ x ∈ A0 S m S.conductor, dep m S.conductor x := Nat.mul_add _ _ _
  have h3 : S.embeddingDim * qq m S.conductor = qq m S.conductor * S.embeddingDim :=
    Nat.mul_comm _ _
  omega

/-- The total depth `τ(X)` bounds `Σ_U δ + (|W| − |U|)` for `U ⊆ W ⊆ X` with positive depths on `W`. -/
lemma tau_ge (U W : Finset ℕ) (hUW : U ⊆ W) (hW : W ⊆ A0 S m c)
    (hpos : ∀ w ∈ W, 1 ≤ dep m c w) :
    ∑ v ∈ U, dep m c v + (W.card - U.card) ≤ ∑ x ∈ A0 S m c, dep m c x := by
  have h1 : ∑ x ∈ W, dep m c x ≤ ∑ x ∈ A0 S m c, dep m c x :=
    Finset.sum_le_sum_of_subset hW
  have h2 : ∑ x ∈ W, dep m c x = ∑ x ∈ W \ U, dep m c x + ∑ v ∈ U, dep m c v :=
    (Finset.sum_sdiff hUW).symm
  have h3 : (W \ U).card ≤ ∑ x ∈ W \ U, dep m c x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun x hx => hpos x (Finset.mem_sdiff.1 hx).1)
  have h4 := Finset.card_sdiff_add_card_eq_card hUW
  omega

end EliahouH2
namespace EliahouH2
open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf
open scoped Classical
variable {S : AddSubmonoid ℕ} {m c : ℕ}
/-- The vertex set of `G(S)`: elements of `X` with a neighbour. -/
noncomputable def Vx (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (A0 S m c).filter (fun x => ∃ y ∈ A0 S m c, x + y ∈ A0 S m c)

lemma mem_Vx {v : ℕ} : v ∈ Vx S m c ↔ v ∈ A0 S m c ∧ ∃ y ∈ A0 S m c, v + y ∈ A0 S m c := by
  unfold Vx
  rw [Finset.mem_filter]

lemma Vx_sub : Vx S m c ⊆ A0 S m c := Finset.filter_subset _ _

lemma Vx_dep (H : Setup S m c) {v : ℕ} (hv : v ∈ Vx S m c) : 1 ≤ dep m c v := by
  obtain ⟨-, y, hy, hvy⟩ := mem_Vx.1 hv
  exact one_le_dep H.mpos (vertex_lt H hy hvy)

lemma mem_Vx_of (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    x ∈ Vx S m c :=
  mem_Vx.2 ⟨hx, y, hy, hxy⟩

lemma mem_Vx_of' (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    y ∈ Vx S m c :=
  mem_Vx.2 ⟨hy, x, hx, by rwa [Nat.add_comm]⟩

end EliahouH2
namespace WilfPairs
open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf EliahouH2 Finset
open scoped Classical
variable {S : AddSubmonoid ℕ} {m c : ℕ}

noncomputable def edges (S : AddSubmonoid ℕ) (m c : ℕ) :=
  ((Vx S m c) ×ˢ (Vx S m c)).filter fun p => p.1 + p.2 ∈ A0 S m c

lemma edges_lower (H : Setup S m c) :
    2 * (NA S m c).card ≤ (edges S m c).card + (Vx S m c).card := by
  let E := edges S m c
  let D := Vx S m c
  let X := NA S m c
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let l : ℕ → ℕ := fun x => x + x
  calc
    2 * X.card = ∑ z ∈ X, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ X, ((E.filter fun p => f p = z).card +
        (D.filter fun x => l x = z).card) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x,y,hx,hy,rfl⟩ := NA_decomp H hz
      have hs := NA_sub hz
      have ux := mem_Vx_of hx hy hs
      have uy := mem_Vx_of' hx hy hs
      have hxy : (x,y) ∈ E.filter (fun p => f p = x + y) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ux, uy⟩, hs⟩, rfl⟩
      by_cases h : x = y
      · have hxx : x ∈ D.filter (fun a => l a = x + y) :=
          mem_filter.mpr ⟨ux, congrArg (x + ·) h⟩
        exact le_trans (by decide : 2 ≤ 1 + 1)
          (Nat.add_le_add (card_pos.mpr ⟨_, hxy⟩) (card_pos.mpr ⟨_, hxx⟩))
      · have hyx : (y,x) ∈ E.filter (fun p => f p = x + y) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨uy, ux⟩,
            show y + x ∈ A0 S m c by rwa [add_comm]⟩, add_comm y x⟩
        exact le_trans (one_lt_card.mpr ⟨_, hxy, _, hyx, fun e => h (congrArg Prod.fst e)⟩)
          (Nat.le_add_right _ _)
    _ ≤ E.card + D.card := by
      rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter E X f,
        sum_card_fiberwise_eq_card_filter D X l]
      exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

lemma double_sum_bound (D : Finset ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ D ×ˢ D, (f p.1 + f p.2) = 2 * D.card * ∑ x ∈ D, f x := by
  rw [sum_product]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  ring

lemma edges_upper (H : Setup S m c) :
    (qq m c - 3) * (edges S m c).card ≤
      2 * (Vx S m c).card * ∑ x ∈ Vx S m c, (dep m c x - 1) := by
  let f x := dep m c x - 1
  let D := Vx S m c
  calc
    _ = ∑ _p ∈ edges S m c, (qq m c - 3) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ edges S m c, (f p.1 + f p.2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, hxy⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have := edge_bound H (Vx_sub hx) (Vx_sub hy) hxy
      unfold f
      omega
    _ ≤ ∑ p ∈ D ×ˢ D, (f p.1 + f p.2) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := double_sum_bound D f

lemma ap_sum (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) + (∑ x ∈ apSet S m c, dep m c x) * m =
    m * c + ∑ r ∈ range m, r := by
  let A := apSet S m c
  let f x := x + dep m c x * m - c
  have hf (x) (hx : x ∈ A) := dep_spec (c := c) H.mpos (((mem_apSet H).mp hx).lt H)
  have hi : Set.InjOn f A := by
    intro x hx y hy h
    apply ap_eq_of_mod_eq H ((mem_apSet H).mp hx) ((mem_apSet H).mp hy)
    have h1 := hf x hx
    have h2 := hf y hy
    unfold f at h
    have e : x + dep m c x * m = y + dep m c y * m := by omega
    simpa only [Nat.add_mul_mod_self_right] using congrArg (· % m) e
  have him : A.image f = range m := by
    apply eq_of_subset_of_card_le
    · intro i hi'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
      rw [mem_range]
      have := hf x hx
      unfold f
      omega
    · rw [card_image_of_injOn hi, card_range, show A.card = m from card_apSet H]
  rw [sum_mul, ← sum_add_distrib, ← him, sum_image hi]
  calc
    _ = ∑ x ∈ A, (c + f x) := by
      apply sum_congr rfl
      intro x hx
      have := hf x hx
      unfold f
      omega
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, show A.card = m from card_apSet H]

/- Count all arithmetic progressions of a given step ending at x.
   Every factorization contributes at most this many copies of the step.
   This avoids having to choose compatible factorizations. -/
def stepGap (g y x : ℕ) : Prop := ∃ k : ℕ, y + (k + 1) * g = x

noncomputable def bases (A : Finset ℕ) (g x : ℕ) :=
  A.filter fun y => stepGap g y x

lemma ap_summand (H : Setup S m c) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a + b ∈ apSet S m c) : a ∈ apSet S m c := by
  apply (mem_apSet H).mpr
  refine ⟨ha, ?_⟩
  rintro ⟨hle,hs⟩
  apply ((mem_apSet H).mp hab).2
  exact ⟨by omega, by rw [show a + b - m = a - m + b by omega]; exact S.add_mem hs hb⟩

lemma first_atom (H : Setup S m c) {x : ℕ} (hx : x ∈ A0 S m c) :
    ∃ b ∈ (Gf S m c).erase m, ∃ y ∈ apSet S m c, x = y + b := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ha : x ∈ (Gf S m c).erase m
    · exact ⟨x, ha, 0, (mem_apSet H).mpr (isAp_zero H), (zero_add x).symm⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := NA_decomp H (mem_sdiff.mpr ⟨hx, ha⟩)
    have := A0_gt H hv
    obtain ⟨b,hb,y,hy,rfl⟩ := ih u (by omega) hu
    have hsum : y + v + b ∈ apSet S m c := by
      rw [add_right_comm]
      exact mem_of_mem_erase hx
    exact ⟨b,hb,y+v,ap_summand H (S.add_mem ((mem_apSet H).mp hy).1 (A0_mem H hv))
      (A0_mem H (Gf_erase_sub H hb)) hsum, add_right_comm y b v⟩

lemma bases_more (H : Setup S m c) {x b g : ℕ} (hx : x ∈ apSet S m c)
    (hb : b ∈ A0 S m c) (hg : g ∈ A0 S m c) (hxb : x + b ∈ apSet S m c) :
    (bases (apSet S m c) g x).card * g + (if b = g then b else 0) ≤
      (bases (apSet S m c) g (x+b)).card * g := by
  let A := apSet S m c
  split
  next he =>
    subst g
    have hpos := A0_gt H hb
    have hx' : x ∉ bases A b x := by
      intro hx'
      obtain ⟨k,hk⟩ := (mem_filter.mp hx').2
      rw [Nat.succ_mul] at hk
      omega
    have hsub : insert x (bases A b x) ⊆ bases A b (x+b) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact mem_filter.mpr ⟨hx, 0, by simp⟩
      obtain ⟨hy',k,hk⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hy', k+1, by rw [Nat.succ_mul (k+1), ← add_assoc, hk]⟩
    have hh := card_le_card hsub
    rw [card_insert_of_notMem hx'] at hh
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b hh
  next _ =>
    rw [add_zero]
    apply Nat.mul_le_mul_right
    apply card_le_card_of_injOn (fun y => y + b)
    · intro y hy
      obtain ⟨hy',k,hk⟩ := mem_filter.mp hy
      have h : y + b + (k+1)*g = x+b := by rw [add_right_comm, hk]
      exact mem_filter.mpr ⟨ap_summand H (S.add_mem ((mem_apSet H).mp hy').1 (A0_mem H hb))
        (mul_mem' (A0_mem H hg) _) (h.symm ▸ hxb), k, h⟩
    · intro y _ z _ e
      exact Nat.add_right_cancel e

lemma cost (H : Setup S m c) {x : ℕ} (hx : x ∈ apSet S m c) :
    x ≤ ∑ g ∈ (Gf S m c).erase m, (bases (apSet S m c) g x).card * g := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx0 : x = 0
    · subst x; exact Nat.zero_le _
    obtain ⟨b,hb,y,hy,rfl⟩ := first_atom H (mem_erase.mpr ⟨hx0,hx⟩)
    have hba := Gf_erase_sub H hb
    have := A0_gt H hba
    let G := (Gf S m c).erase m
    have he : (∑ g ∈ G, if b = g then b else 0) = b := by simp [G, hb]
    calc
      _ ≤ (∑ g ∈ G, (bases (apSet S m c) g y).card * g) + b :=
        Nat.add_le_add_right (ih y (by omega) hy) _
      _ = ∑ g ∈ G, ((bases (apSet S m c) g y).card * g + (if b = g then b else 0)) :=
        by rw [sum_add_distrib, he]
      _ ≤ _ := sum_le_sum fun g hg => bases_more H hy hba (Gf_erase_sub H hg) hx

lemma progressions (H : Setup S m c) {g y : ℕ} (hg : g ∈ A0 S m c)
    (hy : y ∈ apSet S m c) :
    ((apSet S m c).filter fun x => stepGap g y x).card * g ≤
      if y + g ∈ A0 S m c then c+m-1-y else 0 := by
  have hpos := A0_gt H hg
  split
  next _ =>
    have hsub : ((apSet S m c).filter fun x => stepGap g y x) ⊆
        (range ((c+m-1-y)/g)).image (fun k => y+(k+1)*g) := by
      intro x hx
      obtain ⟨hx,k,hk⟩ := mem_filter.mp hx
      have := ((mem_apSet H).mp hx).lt H
      refine mem_image.mpr ⟨k,mem_range.mpr ?_,hk⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by change (k + 1) * g ≤ c + m - 1 - y; omega)
    have hh := (card_le_card hsub).trans card_image_le
    rw [card_range] at hh
    exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp hh
  next hn =>
    have hnone : ((apSet S m c).filter fun x => stepGap g y x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,k,hk⟩ := mem_filter.mp hx
      apply hn
      apply mem_erase.mpr
      refine ⟨by omega, ap_summand H
        (S.add_mem ((mem_apSet H).mp hy).1 (A0_mem H hg)) (mul_mem' (A0_mem H hg) k) ?_⟩
      rw [Nat.succ_mul, add_comm (k*g), ← add_assoc] at hk
      rwa [hk]
    simp [hnone]

lemma count_bases (A : Finset ℕ) (g : ℕ) :
    (∑ x ∈ A, (bases A g x).card * g) =
      ∑ y ∈ A, (A.filter fun x => stepGap g y x).card * g := by
  simp only [bases, card_eq_sum_ones, sum_filter, sum_mul, ite_mul, zero_mul]
  exact sum_comm

lemma weight_bound (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) ≤ ∑ y ∈ apSet S m c, ∑ g ∈ (Gf S m c).erase m,
      if y + g ∈ A0 S m c then c+m-1-y else 0 := by
  refine (sum_le_sum fun x hx => cost H hx).trans ?_
  rw [sum_comm, sum_comm (s := apSet S m c)]
  apply sum_le_sum
  intro g hg
  rw [count_bases]
  exact sum_le_sum fun y hy => progressions H (Gf_erase_sub H hg) hy

lemma outside_zero (H : Setup S m c) {y : ℕ} (hy : y ∈ A0 S m c)
    (hn : y ∉ Vx S m c) :
    (∑ g ∈ (Gf S m c).erase m, if y + g ∈ A0 S m c then c+m-1-y else 0) = 0 := by
  apply sum_eq_zero
  intro g hg
  exact if_neg (fun h => hn (mem_Vx_of hy (Gf_erase_sub H hg) h))

lemma vertex_sum (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) ≤
    ((Gf S m c).erase m).card * (c+m-1) +
    (((Gf S m c).erase m).card * (∑ x ∈ Vx S m c, (dep m c x - 1)) * m +
      (edges S m c).card * (2*m)) := by
  let A := apSet S m c
  let G := (Gf S m c).erase m
  let V := Vx S m c
  let F := fun y g => if y + g ∈ A0 S m c then c+m-1-y else 0
  have h0 : 0 ∈ A := (mem_apSet H).mpr (isAp_zero H)
  have hm : (∑ g ∈ G, F 0 g) ≤ G.card * (c+m-1) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro g _
    unfold F
    split <;> omega
  have hs : (∑ y ∈ V, ∑ g ∈ G, F y g) = ∑ y ∈ A.erase 0, ∑ g ∈ G, F y g :=
    sum_subset Vx_sub (fun _ hy hn => outside_zero H hy hn)
  have h1 : (∑ y ∈ V, ∑ _g ∈ G, (dep m c y - 1) * m) =
      G.card * (∑ y ∈ V, (dep m c y - 1)) * m := by
    simp only [sum_const, smul_eq_mul, ← mul_sum, ← sum_mul, mul_assoc]
  have h2 : (∑ y ∈ V, ∑ g ∈ G, if y + g ∈ A0 S m c then 2*m else 0) ≤
      (edges S m c).card * (2*m) := by
    let E := (V ×ˢ G).filter fun p => p.1 + p.2 ∈ A0 S m c
    have hsub : E ⊆ edges S m c := by
      rintro ⟨y,g⟩ hp
      obtain ⟨hp,hyg⟩ := mem_filter.mp hp
      obtain ⟨hy,hg⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨hy,mem_Vx_of' (Vx_sub hy) (Gf_erase_sub H hg) hyg⟩,hyg⟩
    calc
      _ = ∑ _p ∈ E, 2*m := by unfold E; rw [sum_filter, sum_product]
      _ = E.card * (2*m) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  have h3 : (∑ y ∈ V, ∑ g ∈ G, F y g) ≤
      ∑ y ∈ V, ∑ g ∈ G, ((dep m c y - 1) * m + if y+g ∈ A0 S m c then 2*m else 0) := by
    refine sum_le_sum fun y hy => sum_le_sum fun g _ => ?_
    have hdep := Vx_dep H hy
    have hd := (A0_dep_spec H (Vx_sub hy)).1
    have he := Nat.sub_add_cancel hdep
    have hmul := congrArg (· * m) he
    rw [add_mul,one_mul] at hmul
    unfold F
    split <;> omega
  simp only [sum_add_distrib] at h3
  have h4 : (∑ y ∈ A, ∑ g ∈ G, F y g) =
      (∑ g ∈ G, F 0 g) + ∑ y ∈ V, ∑ g ∈ G, F y g := by
    rw [hs]
    exact (add_sum_erase A (fun y => ∑ g ∈ G, F y g) h0).symm
  refine (weight_bound H).trans ?_
  rw [h4]
  exact Nat.add_le_add hm (h3.trans (Nat.add_le_add h1.le h2))

lemma bench {m c e d t s n q R X K : ℕ}
    (he : d + 1 = e) (hm : 3*e < m) (hc : c ≤ q*m) (hn : q+t+s ≤ n)
    (hlo : X + n*m = m*c + K) (hk : K*2 = m*(m-1))
    (hup : X ≤ d*(c+m-1) + (d*s*m + R*(2*m))) (hbad : e*n < c) :
    d*t < 2*R := by
  subst e
  have hm0 : 0 < m := by omega
  have hh : d*m ≤ K := by
    have := Nat.mul_le_mul_left m (show 2*d ≤ m-1 by omega)
    nlinarith only [hk,this]
  have hh1 := Nat.mul_le_mul_left d (show c+m-1 ≤ q*m+m by omega)
  have hh2 := Nat.mul_le_mul_left (d*m) hn
  have hh3 := Nat.mul_lt_mul_of_pos_left hbad hm0
  by_contra! h
  have hh4 := Nat.mul_le_mul_left m h
  nlinarith only [hh,hh1,hh2,hh3,hh4,hlo,hup]

lemma totals (H : Setup S m S.conductor) :
    qq m S.conductor + (Vx S m S.conductor).card +
      (∑ x ∈ Vx S m S.conductor, (dep m S.conductor x - 1)) ≤ sporadicCount S := by
  rw [sporadic_eq H, add_assoc]
  apply Nat.add_le_add_left
  refine le_trans (b := ∑ x ∈ Vx S m S.conductor, dep m S.conductor x) ?_
    (sum_le_sum_of_subset Vx_sub)
  rw [card_eq_sum_ones, ← sum_add_distrib]
  exact sum_le_sum fun x hx => by have := Vx_dep H hx; omega

lemma two_mul_le_add_sq (a b : ℕ) : 2 * a * b ≤ a * a + b * b := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

lemma numeric_mid {d e h t s q R : ℕ} (he : d + 1 = e) (he4 : 4 ≤ e) (hh : 2 * e < h)
    (hbig : 7 * h ≤ 2 * e * d) (hqlo : 5 ≤ q) (hqhi : q ≤ 9) (hbad : e * (t + s) < q * h)
    (hlo : 2 * h ≤ R + t) (hsq : R ≤ t * t) (hup : (q - 3) * R ≤ 2 * t * s)
    (hbound : d * t < 2 * R) : False := by
  have ht : 0 < t := by
    by_contra! hh'
    simp [show t = 0 by omega] at hsq
    omega
  have hdt : d < 2 * t := by
    apply (Nat.mul_lt_mul_right ht).mp
    nlinarith only [hbound, hsq]
  have he2t : e ≤ 2 * t := by omega
  have h1 : 2 * t * (e * (t + s) + 1) ≤ 2 * t * (q * h) := Nat.mul_le_mul_left (2 * t) hbad
  have h2 : e * ((q - 3) * R) ≤ e * (2 * t * s) := Nat.mul_le_mul_left e hup
  have h3 : e * (q - 3) * (2 * h) ≤ e * (q - 3) * (R + t) := Nat.mul_le_mul_left (e * (q - 3)) hlo
  have hparab : 2 * e * t * t + 2 * e * (q - 3) * h + 2 * t ≤ (2 * q * h + e * (q - 3)) * t := by
    nlinarith only [h1, h2, h3]
  have hq3 : 0 < q - 3 := by omega
  have hd4s : d * (q - 3) < 4 * s := by
    apply (Nat.mul_lt_mul_left ht).mp
    nlinarith only [Nat.mul_lt_mul_of_pos_left hbound hq3, hup]
  have hh1 := Nat.mul_le_mul_left h hbig
  have hh2 := Nat.mul_le_mul_left (e * d) hbig
  have hh3 := Nat.mul_le_mul_left (e * e) hh.le
  have hh4 := Nat.mul_le_mul_left (e * e) he4
  have hh5 := congrArg (e * ·) he
  have hh6 := congrArg ((e * e) * ·) he
  have hh7 := congrArg ((e * h) * ·) he
  rcases (show q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 by omega) with rfl | rfl | rfl | rfl | rfl
  · have hp8 := Nat.mul_le_mul_left (8 * e) hparab
    have hsq2 := two_mul_le_add_sq (4 * e * t) (10 * h + 2 * e)
    have het8 := Nat.mul_le_mul_left (8 * e) he2t
    nlinarith only [hp8, hsq2, het8, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hbig, hh, he4]
  · have hp8 := Nat.mul_le_mul_left (8 * e) hparab
    have hsq2 := two_mul_le_add_sq (4 * e * t) (12 * h + 3 * e)
    have het8 := Nat.mul_le_mul_left (8 * e) he2t
    nlinarith only [hp8, hsq2, het8, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hbig, hh, he4]
  · have hp8 := Nat.mul_le_mul_left (8 * e) hparab
    have hsq2 := two_mul_le_add_sq (4 * e * t) (14 * h + 4 * e)
    have het8 := Nat.mul_le_mul_left (8 * e) he2t
    nlinarith only [hp8, hsq2, het8, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hbig, hh, he4]
  · have hub : 4 * e * t + 5 * (e * d) + e + 4 ≤ 32 * h := by
      have hb4 := Nat.mul_le_mul_left 4 hbad
      have hs4 := Nat.mul_le_mul_left e (show 5 * d + 1 ≤ 4 * s by omega)
      nlinarith only [hb4, hs4]
    have hp8 := Nat.mul_le_mul_left (8 * e) hparab
    zify at hp8 hub hh1 hh2 hh3 hh4 hh5 hh6 hh7 hbig hh he4
    set v : ℤ := 16 * (h : ℤ) + 5 * (e : ℤ)
    set u : ℤ := 32 * (h : ℤ) - (5 * ((e : ℤ) * (d : ℤ)) + (e : ℤ) + 4)
    have hvu : 0 ≤ v - u := by nlinarith only [hbig, hh, he4, hh5]
    have hmon : (v - u) * (v - u) ≤ (v - 4 * (e : ℤ) * (t : ℤ)) * (v - 4 * (e : ℤ) * (t : ℤ)) :=
      mul_self_le_mul_self hvu (by linarith only [hub])
    nlinarith only [hp8, hmon, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hbig, hh, he4]
  · have he9 : 9 ≤ e := by
      have : 7 * (2 * e + 1) ≤ 2 * e * d := le_trans (by omega) hbig
      nlinarith only [this, hh5]
    have hub : 4 * e * t + 6 * (e * d) + e + 4 ≤ 36 * h := by
      have hb4 := Nat.mul_le_mul_left 4 hbad
      have hs4 := Nat.mul_le_mul_left e (show 6 * d + 1 ≤ 4 * s by omega)
      nlinarith only [hb4, hs4]
    have hp8 := Nat.mul_le_mul_left (8 * e) hparab
    zify at hp8 hub hbig hh he9
    have hd_eq : (d : ℤ) = (e : ℤ) - 1 := by omega
    rw [hd_eq] at hub hbig
    set v : ℤ := 18 * (h : ℤ) + 6 * (e : ℤ)
    set u : ℤ := 36 * (h : ℤ) - (6 * ((e : ℤ) * ((e : ℤ) - 1)) + (e : ℤ) + 4)
    have hvu : 0 ≤ v - u := by nlinarith only [hbig, hh, he9]
    have hmon : (v - u) * (v - u) ≤ (v - 4 * (e : ℤ) * (t : ℤ)) * (v - 4 * (e : ℤ) * (t : ℤ)) :=
      mul_self_le_mul_self hvu (by linarith only [hub])
    have hdisc : 96 * (e : ℤ) * (e : ℤ) * (h : ℤ) + (v - u) * (v - u) ≤ v * v := by
      nlinarith only [hp8, hmon]
    rcases (show e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 13 ∨ 14 ≤ e by omega) with
      rfl | rfl | rfl | rfl | rfl | he14
    · dsimp only [v, u] at hdisc; push_cast at hdisc hbig hh; ring_nf at hdisc; omega
    · dsimp only [v, u] at hdisc; push_cast at hdisc hbig hh; ring_nf at hdisc; omega
    · dsimp only [v, u] at hdisc; push_cast at hdisc hbig hh; ring_nf at hdisc; omega
    · dsimp only [v, u] at hdisc; push_cast at hdisc hbig hh; ring_nf at hdisc; omega
    · dsimp only [v, u] at hdisc; push_cast at hdisc hbig hh; ring_nf at hdisc; omega
    · have he14z : (0 : ℤ) ≤ (e : ℤ) - 14 := by omega
      set N : ℤ := (e : ℤ) - 14
      have heN : (e : ℤ) = N + 14 := by omega
      set B : ℤ := 2 * (e : ℤ) * ((e : ℤ) - 1) - 7 * (h : ℤ)
      have hBnn : 0 ≤ B := by dsimp only [B]; linarith only [hbig]
      have hid : 7 * (96 * (e : ℤ) * (e : ℤ) * (h : ℤ) + (v - u) * (v - u) - v * v) =
          12 * N ^ 4 + 492 * N ^ 3 + 6859 * N ^ 2 + 34812 * N + 32172 +
          B * (120 * (e : ℤ) ^ 2 + 252 * (e : ℤ) + 144) := by
        dsimp only [v, u, B, N]; ring
      have hBmul : 0 ≤ B * (120 * (e : ℤ) ^ 2 + 252 * (e : ℤ) + 144) :=
        mul_nonneg hBnn (by positivity)
      have hNpos : 0 < 12 * N ^ 4 + 492 * N ^ 3 + 6859 * N ^ 2 + 34812 * N + 32172 := by
        have : 0 ≤ 12 * N ^ 4 + 492 * N ^ 3 + 6859 * N ^ 2 + 34812 * N := by positivity
        linarith
      linarith only [hdisc, hid, hBmul, hNpos]

lemma quadratic_mid (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (he4 : 4 ≤ S.embeddingDim)
    (hlo : 3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (hc_lo : 4 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor)
    (hc_hi : S.conductor ≤ 9 * sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (hhi : 7 * sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ S.embeddingDim * (2 * S.embeddingDim + 5)) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hcpos : 0 < S.conductor := by omega
  have hcmem : ∀ y, S.conductor ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨S.conductor, hcpos, hcmem _ le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have H : Setup S m S.conductor :=
    ⟨hmpos, hmS, fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩, hcpos, hcmem⟩
  let d := ((Gf S m S.conductor).erase m).card
  let a := (NA S m S.conductor).card
  let t := (Vx S m S.conductor).card
  let q := qq m S.conductor
  let s := ∑ x ∈ Vx S m S.conductor, (dep m S.conductor x - 1)
  have hcard : d + 1 = S.embeddingDim := by
    rw [embeddingDim_eq H]
    exact card_erase_add_one (m_mem_Gf H)
  have ha : a + S.embeddingDim = m := card_NA H
  have hqlo : 5 ≤ q := by
    unfold q qq
    apply (Nat.le_div_iff_mul_le hmpos).2
    omega
  have hqhi : q ≤ 9 := by
    unfold q qq
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hmpos).2 (by omega))
  have hc : S.conductor ≤ q * m := c_le_qm hmpos
  have hsize : 7 * a ≤ 2 * S.embeddingDim * d := by
    nlinarith only [ha, hhi, congrArg (S.embeddingDim * ·) hcard]
  by_contra! hbad
  have hn : q + t + s ≤ sporadicCount S := totals H
  have hs : S.embeddingDim * (t + s) < q * a := by
    nlinarith only [Nat.mul_le_mul_left S.embeddingDim hn, hbad, hc, congrArg (q * ·) ha]
  have ap := ap_sum H
  rw [← card_L H] at ap
  have hb := bench hcard hlo hc hn ap (sum_range_id_mul_two m) (vertex_sum H) hbad
  have hsub : (edges S m S.conductor).card ≤ t * t := by
    rw [show t * t = ((Vx S m S.conductor) ×ˢ (Vx S m S.conductor)).card by rw [card_product]]
    exact card_le_card (filter_subset _ _)
  exact numeric_mid hcard he4 (by omega : 2 * S.embeddingDim < a) hsize hqlo hqhi hs
    (edges_lower H) hsub (edges_upper H) hb

end WilfPairs

end OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

open OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro S hS m e he4 h3e hc4 hc9 h7m
  exact WilfPairs.quadratic_mid S hS he4 h3e hc4 hc9 h7m
