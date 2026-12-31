import OMAReductions.R_opg_olsons_conjecture_R2

-- Proof of opg-olsons-conjecture.R2.H1
-- Credit: @ordinarybob

/-! # Lifting ordered product-one subsequences through an odd prime normal kernel

We prove `OMA.R_opg_olsons_conjecture_R2.H1`, establishing the prime-order normal
subgroup induction step (Theorem 2.1 and Lemmas 2.2-2.4) of Guoqing Wang,
*A Proof of Olson's Conjecture on the Erdos-Ginzburg-Ziv Theorem*
(Hexagon 2612.10229v1, December 28, 2026).

Part 1 develops self-contained additive combinatorics in `ZMod p`: the
Cauchy-Davenport theorem, Vosper's theorem for critical pairs, mean additivity
for minimal sumsets, uniqueness of common differences up to sign, and mean
determination of arithmetic progressions.

Part 2 formalizes circles with weighted gap lists of mandatory subsets of the
normal prime-order kernel `K`, proves interval removal and commutation,
terminal value independence (Lemma 2.2), goodness on rigid circles (Lemma 2.3),
and realization of `q * c(W) + D(W)` (Lemma 2.4), yielding `H1`.
-/

namespace OlsonPrime

open Finset
open scoped Pointwise

section ZModAdditive

variable {p : ℕ} [Fact p.Prime]

private lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos

private lemma exists_step_out {A : Finset (ZMod p)} (hAne : A.Nonempty) (hAlt : A.card < p)
    {d : ZMod p} (hd : d ≠ 0) : ∃ a ∈ A, a + d ∉ A := by
  by_contra h
  push Not at h
  obtain ⟨a₀, ha₀⟩ := hAne
  have hall : ∀ k : ℕ, a₀ + (k : ZMod p) * d ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha₀
    | succ k ih =>
      have h1 := h (a₀ + (k : ZMod p) * d) ih
      push_cast
      convert h1 using 1
      ring
  have hsub : (univ : Finset (ZMod p)) ⊆ A := by
    intro x _
    have hval : ((x - a₀) * d⁻¹).val < p := ZMod.val_lt _
    have hk := hall ((x - a₀) * d⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel] at hk
    exact hk
  have hle : p ≤ A.card := by
    simpa [ZMod.card] using card_le_card hsub
  omega

private lemma card_add_ge_left {A B : Finset (ZMod p)} (hBne : B.Nonempty) :
    A.card ≤ (A + B).card := by
  obtain ⟨b, hb⟩ := hBne
  calc A.card = (A.image (· + b)).card := (card_image_of_injective A (add_left_injective b)).symm
    _ ≤ (A + B).card := card_le_card fun x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact add_mem_add ha hb

private lemma card_add_ge_right {A B : Finset (ZMod p)} (hAne : A.Nonempty) :
    B.card ≤ (A + B).card := by
  rw [add_comm]
  exact card_add_ge_left hAne

private lemma cauchy_davenport_aux :
    ∀ (n : ℕ) (A B : Finset (ZMod p)), B.card = n → A.Nonempty → B.Nonempty →
      min p (A.card + B.card - 1) ≤ (A + B).card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A B hBn hAne hBne
    by_cases hfull : p ≤ (A + B).card
    · exact (min_le_left _ _).trans hfull
    by_cases hB1 : B.card ≤ 1
    · have hBeq : B.card = 1 := le_antisymm hB1 (card_pos.mpr hBne)
      have hle := card_add_ge_left (A := A) hBne
      exact (min_le_right _ _).trans (by omega)
    have hAlt : A.card < p := lt_of_le_of_lt (card_add_ge_left hBne) (lt_of_not_ge hfull)
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := one_lt_card.mp (by omega : 1 < B.card)
    have hd : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨a, ha, had⟩ := exists_step_out hAne hAlt hd
    let t : ZMod p := a - b₁
    let A' : Finset (ZMod p) := A ∪ B.image (· + t)
    let B' : Finset (ZMod p) := B.filter (fun x => x + t ∈ A)
    have hB'ne : B'.Nonempty := ⟨b₁, mem_filter.mpr ⟨hb₁, by dsimp [t]; rw [add_sub_cancel]; exact ha⟩⟩
    have hb₂_not : b₂ ∉ B' := by
      intro hmem
      have h1 := (mem_filter.mp hmem).2
      have h2 : b₂ + t = a + (b₂ - b₁) := by dsimp [t]; ring
      rw [h2] at h1
      exact had h1
    have hB'lt : B'.card < n := by
      rw [← hBn]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ B, fun h => hb₂_not (h ▸ hb₂)⟩)
    have hA'ne : A'.Nonempty := hAne.mono subset_union_left
    have hinter : A ∩ B.image (· + t) = B'.image (· + t) := by
      ext x
      simp only [mem_inter, mem_image, mem_filter, B']
      constructor
      · rintro ⟨hxA, b, hbB, rfl⟩; exact ⟨b, ⟨hbB, hxA⟩, rfl⟩
      · rintro ⟨b, ⟨hbB, hbtA⟩, rfl⟩; exact ⟨hbtA, b, hbB, rfl⟩
    have hcard_sum : A'.card + B'.card = A.card + B.card := by
      have h1 := card_union_add_card_inter A (B.image (· + t))
      rw [hinter, card_image_of_injective B (add_left_injective t),
        card_image_of_injective B' (add_left_injective t)] at h1
      exact h1
    have hsub : A' + B' ⊆ A + B := by
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      obtain ⟨hvB, hvtA⟩ := mem_filter.mp hv
      rcases mem_union.mp hu with huA | huB
      · exact add_mem_add huA hvB
      · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huB
        have : b + t + v = (v + t) + b := by ring
        rw [this]
        exact add_mem_add hvtA hbB
    have hrec := ih B'.card hB'lt A' B' rfl hA'ne hB'ne
    rw [hcard_sum] at hrec
    exact hrec.trans (card_le_card hsub)

lemma cauchy_davenport {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card :=
  cauchy_davenport_aux B.card A B rfl hA hB

/-- Weight `w(A) = |A| - 1`. -/
def wt (A : Finset (ZMod p)) : ℕ := A.card - 1

lemma wt_add_ge {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (p - 1) (wt A + wt B) ≤ wt (A + B) := by
  have hcd := cauchy_davenport hA hB
  have ha := card_pos.mpr hA
  have hb := card_pos.mpr hB
  have hab := card_pos.mpr (hA.add hB)
  unfold wt
  omega

lemma minimal_cancel {X Y Z : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : (X + Y).card = X.card + Y.card - 1) (hXZ : (X + Z).card = X.card + Z.card - 1)
    (hlt : (X + Y).card < p) (heq : X + Y = X + Z) : Y = Z := by
  have hsub : X + (Y ∪ Z) ⊆ X + Y := by
    intro w hw
    obtain ⟨x, hx, u, hu, rfl⟩ := mem_add.mp hw
    rcases mem_union.mp hu with h | h
    · exact add_mem_add hx h
    · rw [heq]; exact add_mem_add hx h
  have hYZne : (Y ∪ Z).Nonempty := hY.mono subset_union_left
  have hcd := cauchy_davenport hX hYZne
  have hle : (X + (Y ∪ Z)).card ≤ (X + Y).card := card_le_card hsub
  have hYcard : Y.card = Z.card := by
    have hx := card_pos.mpr hX
    have hy := card_pos.mpr hY
    have hz := card_pos.mpr hZ
    rw [heq] at hXY
    omega
  have hUle : (Y ∪ Z).card ≤ Y.card := by
    have hx := card_pos.mpr hX
    have hy := card_pos.mpr hY
    omega
  have hYeq : Y = Y ∪ Z := eq_of_subset_of_card_le subset_union_left hUle
  have hZeq : Z = Y ∪ Z := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hYeq.trans hZeq.symm

/-- Arithmetic progression `{a + i * d | i < k}` in `ZMod p`. -/
def AP (a : ZMod p) (k : ℕ) (d : ZMod p) : Finset (ZMod p) :=
  (range k).image fun i : ℕ => a + (i : ZMod p) * d

def IsAP (A : Finset (ZMod p)) (d : ZMod p) : Prop :=
  ∃ a, A = AP a A.card d

lemma card_AP {a d : ZMod p} {k : ℕ} (hd : d ≠ 0) (hk : k ≤ p) :
    (AP a k d).card = k := by
  unfold AP
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have h1 : ((i : ZMod p) - (j : ZMod p)) * d = 0 := by
    have := sub_eq_zero.mpr h
    linear_combination this
  have h2 : (i : ZMod p) = (j : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
  have hi' : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hk)
  have hj' : ((j : ZMod p)).val = j := ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hk)
  rw [← hi', ← hj', h2]

lemma isAP_neg_diff {A : Finset (ZMod p)} {d : ZMod p} (hA : IsAP A d) :
    IsAP A (-d) := by
  obtain ⟨a, ha⟩ := hA
  by_cases h0 : A.card = 0
  · refine ⟨a, ?_⟩
    rw [ha, h0]; simp [AP]
  refine ⟨a + ((A.card - 1 : ℕ) : ZMod p) * d, ?_⟩
  conv_lhs => rw [ha]
  ext x
  simp only [AP, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨A.card - 1 - i, by omega, ?_⟩
    have hcast : ((A.card - 1 - i : ℕ) : ZMod p) = ((A.card - 1 : ℕ) : ZMod p) - (i : ZMod p) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast]; ring
  · rintro ⟨j, hj, rfl⟩
    refine ⟨A.card - 1 - j, by omega, ?_⟩
    have hcast : ((A.card - 1 - j : ℕ) : ZMod p) = ((A.card - 1 : ℕ) : ZMod p) - (j : ZMod p) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast]; ring

lemma isAP_add_AP {a b d : ZMod p} {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    AP a k d + AP b l d = AP (a + b) (k + l - 1) d := by
  ext x
  simp only [mem_add, AP, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + j, by omega, ?_⟩
    push_cast; ring
  · rintro ⟨m, hm, rfl⟩
    by_cases hmk : m < k
    · refine ⟨a + (m : ZMod p) * d, ⟨m, hmk, rfl⟩, b + ((0 : ℕ) : ZMod p) * d, ⟨0, by omega, rfl⟩, ?_⟩
      simp; ring
    · refine ⟨a + ((k - 1 : ℕ) : ZMod p) * d, ⟨k - 1, by omega, rfl⟩,
        b + ((m - (k - 1) : ℕ) : ZMod p) * d, ⟨m - (k - 1), by omega, rfl⟩, ?_⟩
      have hcast : ((k - 1 : ℕ) : ZMod p) + ((m - (k - 1) : ℕ) : ZMod p) = (m : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      linear_combination hcast * d

lemma isAP_add {A B : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hA : A.Nonempty) (hB : B.Nonempty) (hpA : IsAP A d) (hpB : IsAP B d)
    (hle : A.card + B.card - 1 ≤ p) :
    IsAP (A + B) d := by
  obtain ⟨a, ha⟩ := hpA
  obtain ⟨b, hb⟩ := hpB
  have h1 := card_pos.mpr hA
  have h2 := card_pos.mpr hB
  have hsum : A + B = AP (a + b) (A.card + B.card - 1) d := by
    conv_lhs => rw [ha, hb]
    exact isAP_add_AP h1 h2
  have hcard : (A + B).card = A.card + B.card - 1 := by
    rw [hsum, card_AP hd hle]
  exact ⟨a + b, by rw [hcard]; exact hsum⟩

lemma card_sdiff_shift_eq_iff {S : Finset (ZMod p)} (d : ZMod p) :
    (S \ S.image (· + d)).card = (S.image (· + d) \ S).card := by
  have h1 := card_sdiff_add_card_inter S (S.image (· + d))
  have h2 := card_sdiff_add_card_inter (S.image (· + d)) S
  rw [inter_comm] at h2
  rw [card_image_of_injective S (add_left_injective d)] at h2
  omega

lemma isAP_of_card_shift_sdiff_one {S : Finset (ZMod p)} {d : ZMod p}
    (hSlt : S.card < p) (hd : d ≠ 0)
    (hdiff : (S.image (· + d) \ S).card = 1) : IsAP S d := by
  have hback : (S \ S.image (· + d)).card = 1 := by
    rw [card_sdiff_shift_eq_iff, hdiff]
  obtain ⟨x, hx⟩ := card_eq_one.mp hback
  have hxmem : x ∈ S \ S.image (· + d) := by rw [hx]; exact mem_singleton_self x
  obtain ⟨hxS, hxNot⟩ := mem_sdiff.mp hxmem
  have hstep_back : ∀ y ∈ S, y - d ∉ S → y = x := by
    intro y hyS hnot
    have : y ∈ S \ S.image (· + d) := by
      refine mem_sdiff.mpr ⟨hyS, ?_⟩
      rintro hyi
      obtain ⟨z, hzS, hz⟩ := mem_image.mp hyi
      have : z = y - d := eq_sub_of_add_eq hz
      exact hnot (this ▸ hzS)
    rw [hx] at this
    exact mem_singleton.mp this
  have hreach : ∀ y ∈ S, ∃ j : ℕ, j < p ∧ y = x + (j : ZMod p) * d ∧
      ∀ r ≤ j, x + (r : ZMod p) * d ∈ S := by
    intro y hyS
    have hex : ∃ j : ℕ, y - (j : ZMod p) * d ∈ S ∧ y - ((j + 1 : ℕ) : ZMod p) * d ∉ S := by
      by_contra hall
      push Not at hall
      have hloop : ∀ j : ℕ, y - (j : ZMod p) * d ∈ S := by
        intro j
        induction j with
        | zero => simpa using hyS
        | succ j ih => exact hall j ih
      have hsub : (univ : Finset (ZMod p)) ⊆ S := by
        intro z _
        have h := hloop ((y - z) * d⁻¹).val
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, sub_sub_cancel] at h
        exact h
      have : p ≤ S.card := by simpa [ZMod.card] using card_le_card hsub
      omega
    let m := Nat.find hex
    obtain ⟨hmS, hmNot⟩ := Nat.find_spec hex
    have hm_eq : y - (m : ZMod p) * d = x := by
      apply hstep_back _ hmS
      have : y - (m : ZMod p) * d - d = y - ((m + 1 : ℕ) : ZMod p) * d := by push_cast; ring
      rwa [this]
    have hlt : m < p := by
      by_contra hge
      push Not at hge
      have hmp : y - ((m - p : ℕ) : ZMod p) * d = y - (m : ZMod p) * d := by
        rw [Nat.cast_sub hge, ZMod.natCast_self, sub_zero]
      have hmp1 : y - (((m - p) + 1 : ℕ) : ZMod p) * d = y - ((m + 1 : ℕ) : ZMod p) * d := by
        rw [Nat.cast_add, Nat.cast_sub hge, ZMod.natCast_self, sub_zero, Nat.cast_add]
      have hmin := Nat.find_min hex (show m - p < m by have := prime_pos (p := p); omega)
      exact hmin ⟨hmp.symm ▸ hmS, hmp1.symm ▸ hmNot⟩
    refine ⟨m, hlt, by linear_combination hm_eq, ?_⟩
    intro r hr
    have heq : x + (r : ZMod p) * d = y - ((m - r : ℕ) : ZMod p) * d := by
      rw [Nat.cast_sub hr]; linear_combination -hm_eq
    rw [heq]
    by_cases hmr : m - r = 0
    · rw [hmr]; simpa using hyS
    · have hltm : m - r - 1 < m := by omega
      have hnot := Nat.find_min hex hltm
      by_contra hbad
      apply hnot
      have hsub1 : ∀ t ≤ m, y - (t : ZMod p) * d ∈ S := by
        intro t ht
        induction t with
        | zero => simpa using hyS
        | succ t ih =>
          by_contra htbad
          exact Nat.find_min hex (show t < m by omega) ⟨ih (by omega), htbad⟩
      exact ⟨hsub1 (m - r - 1) (by omega), by
        have : m - r - 1 + 1 = m - r := by omega
        rwa [this]⟩
  have hAPsub : AP x S.card d ⊆ S := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hi_lt : i < S.card := mem_range.mp hi
    by_contra hnot
    have hbound : ∀ y ∈ S, ∃ j < i, y = x + (j : ZMod p) * d := by
      intro y hy
      obtain ⟨j, _, rfl, hall⟩ := hreach y hy
      by_cases hji : j < i
      · exact ⟨j, hji, rfl⟩
      · exact (hnot (hall i (by omega))).elim
    have hsub : S ⊆ AP x i d := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := hbound y hy
      exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
    have hle : S.card ≤ i := by
      calc S.card ≤ (AP x i d).card := card_le_card hsub
        _ = i := card_AP hd (by omega)
    omega
  exact ⟨x, (eq_of_subset_of_card_le hAPsub (by rw [card_AP hd hSlt.le])).symm⟩

lemma vosper_card_two {A B : Finset (ZMod p)} (hA : A.card = 2) (hB : 2 ≤ B.card)
    (hlt : (A + B).card < p) (heq : (A + B).card = A.card + B.card - 1) :
    ∃ d ≠ 0, IsAP A d ∧ IsAP B d := by
  obtain ⟨a₁, a₂, hne, rfl⟩ := card_eq_two.mp hA
  let d := a₂ - a₁
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsum : ({a₁, a₂} : Finset (ZMod p)) + B =
      (B ∪ B.image (· + d)).image (· + a₁) := by
    ext x
    simp only [mem_add, mem_insert, mem_singleton, mem_image, mem_union]
    constructor
    · rintro ⟨a, rfl | rfl, b, hb, rfl⟩
      · exact ⟨b, Or.inl hb, by ring⟩
      · exact ⟨b + d, Or.inr ⟨b, hb, rfl⟩, by dsimp [d]; ring⟩
    · rintro ⟨u, hu | ⟨b, hb, rfl⟩, rfl⟩
      · exact ⟨a₁, Or.inl rfl, u, hu, by ring⟩
      · exact ⟨a₂, Or.inr rfl, b, hb, by dsimp [d]; ring⟩
  have hcard : (B ∪ B.image (· + d)).card = B.card + 1 := by
    rw [hsum, card_image_of_injective _ (add_left_injective a₁)] at heq
    rw [card_pair hne] at heq
    omega
  have hsdiff : (B.image (· + d) \ B).card = 1 := by
    have h1 := card_union_add_card_inter B (B.image (· + d))
    have h2 := card_sdiff_add_card_inter (B.image (· + d)) B
    rw [inter_comm] at h2
    rw [card_image_of_injective _ (add_left_injective d)] at h1 h2
    omega
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBlt : B.card < p := by
    have := card_add_ge_right (A := ({a₁, a₂} : Finset (ZMod p))) (B := B) (insert_nonempty _ _)
    omega
  refine ⟨d, hd, ⟨a₁, ?_⟩, isAP_of_card_shift_sdiff_one hBlt hd hsdiff⟩
  rw [card_pair hne]
  ext x
  simp only [AP, mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by dsimp [d]; simp⟩
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | _ | i
    · left; simp
    · right; dsimp [d]; simp
    · omega

lemma ap_of_add_ap {A B : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hA : 2 ≤ A.card) (hB : 1 ≤ B.card) (hpA : IsAP A d)
    (hlt : (A + B).card < p) (heq : (A + B).card = A.card + B.card - 1) :
    IsAP B d := by
  obtain ⟨a, ha⟩ := hpA
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBlt : B.card < p := by
    have := card_add_ge_right (A := A) (B := B) (card_pos.mp (by omega))
    omega
  let S : ℕ → Finset (ZMod p) := fun j => AP a j d + B
  have hS1 : (S 1).card = B.card := by
    have : S 1 = B.image (· + a) := by
      ext x
      simp only [S, AP, mem_add, mem_image, mem_range, Nat.lt_one_iff]
      constructor
      · rintro ⟨_, ⟨i, rfl, rfl⟩, b, hb, rfl⟩; exact ⟨b, hb, by simp [add_comm]⟩
      · rintro ⟨b, hb, rfl⟩; exact ⟨a + ((0 : ℕ) : ZMod p) * d, ⟨0, rfl, rfl⟩, b, hb, by simp [add_comm]⟩
    rw [this, card_image_of_injective _ (add_left_injective a)]
  have hSsucc : ∀ j, 1 ≤ j → j < A.card → (S j).card + 1 ≤ (S (j + 1)).card := by
    intro j hj1 hjlt
    have hSj_sub : S j ⊆ A + B := by
      rw [ha]
      intro x hx
      obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      have hi_lt : i < j := mem_range.mp hi
      exact add_mem_add (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩) hb
    have hSj_lt : (S j).card < p := lt_of_le_of_lt (card_le_card hSj_sub) hlt
    have hSj_ne : (S j).Nonempty := by
      obtain ⟨b, hb⟩ := hBne
      exact ⟨a + b, add_mem_add (mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩) hb⟩
    obtain ⟨u, hu, hud⟩ := exists_step_out hSj_ne hSj_lt hd
    have hsub1 : S j ⊆ S (j + 1) := by
      intro x hx
      obtain ⟨w, hw, b, hb, rfl⟩ := mem_add.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      have hi_lt : i < j := mem_range.mp hi
      exact add_mem_add (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩) hb
    have hud_mem : u + d ∈ S (j + 1) := by
      obtain ⟨w, hw, b, hb, rfl⟩ := mem_add.mp hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
      have hi_lt : i < j := mem_range.mp hi
      have h1 : a + (i : ZMod p) * d + b + d = (a + ((i + 1 : ℕ) : ZMod p) * d) + b := by
        push_cast; ring
      rw [h1]
      exact add_mem_add (mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), rfl⟩) hb
    have hss : insert (u + d) (S j) ⊆ S (j + 1) := insert_subset hud_mem hsub1
    have := card_le_card hss
    rwa [card_insert_of_notMem hud] at this
  have hgrow : ∀ j, 2 ≤ j → j ≤ A.card → (S 2).card + (j - 2) ≤ (S j).card := by
    intro j hj2 hjle
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 2
      · have hk1 : k = 1 := by omega
        subst hk1; simp
      · have h1 := ih (by omega) (by omega)
        have h2 := hSsucc k (by omega) (by omega)
        omega
  have hSA : S A.card = A + B := by simp [S, ← ha]
  have hS2_le : (S 2).card ≤ B.card + 1 := by
    have h := hgrow A.card hA le_rfl
    rw [hSA, heq] at h
    omega
  have hS2_ge : B.card + 1 ≤ (S 2).card := by
    have h := hSsucc 1 le_rfl (by omega)
    rw [hS1] at h
    omega
  have hS2_eq : (S 2).card = B.card + 1 := le_antisymm hS2_le hS2_ge
  have hS2_set : S 2 = (B ∪ B.image (· + d)).image (· + a) := by
    ext x
    simp only [S, AP, mem_add, mem_image, mem_range, mem_union]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, b, hb, rfl⟩
      rcases i with _ | _ | i
      · exact ⟨b, Or.inl hb, by simp; ring⟩
      · exact ⟨b + d, Or.inr ⟨b, hb, rfl⟩, by simp; ring⟩
      · omega
    · rintro ⟨u, hu | ⟨b, hb, rfl⟩, rfl⟩
      · exact ⟨a + ((0 : ℕ) : ZMod p) * d, ⟨0, by omega, rfl⟩, u, hu, by simp; ring⟩
      · exact ⟨a + ((1 : ℕ) : ZMod p) * d, ⟨1, by omega, rfl⟩, b, hb, by simp; ring⟩
  rw [hS2_set, card_image_of_injective _ (add_left_injective a)] at hS2_eq
  have hsdiff : (B.image (· + d) \ B).card = 1 := by
    have h1 := card_union_add_card_inter B (B.image (· + d))
    have h2 := card_sdiff_add_card_inter (B.image (· + d)) B
    rw [inter_comm] at h2
    rw [card_image_of_injective _ (add_left_injective d)] at h1 h2
    omega
  exact isAP_of_card_shift_sdiff_one hBlt hd hsdiff

private lemma comp_dual {A X : Finset (ZMod p)} (hA : A.Nonempty) (hX : X.Nonempty)
    (hlt : (A + X).card < p) (heq : (A + X).card = A.card + X.card - 1) :
    let X' := (univ \ (A + X)).image Neg.neg
    X'.card = p - (A + X).card ∧
    A + X' = (univ \ X).image Neg.neg ∧
    (A + X').card = A.card + X'.card - 1 := by
  intro X'
  have hX'card : X'.card = p - (A + X).card := by
    rw [card_image_of_injective _ neg_injective, card_sdiff, inter_univ, card_univ, ZMod.card]
  have hsub : A + X' ⊆ (univ \ X).image Neg.neg := by
    intro w hw
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.mp hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hznot : z ∉ A + X := (mem_sdiff.mp hz).2
    refine mem_image.mpr ⟨z - a, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, by ring⟩
    intro hza
    have : z = a + (z - a) := by ring
    exact hznot (this ▸ add_mem_add ha hza)
  have hX'ne : X'.Nonempty := card_pos.mp (by omega)
  have hcd := cauchy_davenport hA hX'ne
  have htarget : ((univ \ X).image Neg.neg).card = p - X.card := by
    rw [card_image_of_injective _ neg_injective, card_sdiff, inter_univ, card_univ, ZMod.card]
  have hle : (A + X').card ≤ p - X.card := by
    rw [← htarget]; exact card_le_card hsub
  have ha := card_pos.mpr hA
  have hx := card_pos.mpr hX
  have hcard_eq : (A + X').card = p - X.card := by omega
  have hset_eq : A + X' = (univ \ X).image Neg.neg :=
    eq_of_subset_of_card_le hsub (by rw [htarget, hcard_eq])
  exact ⟨hX'card, hset_eq, by omega⟩

private lemma ap_of_comp_neg {S : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hS : 1 ≤ S.card) (hSlt : S.card < p) (hp : IsAP ((univ \ S).image Neg.neg) d) :
    IsAP S d := by
  let C := (univ \ S).image Neg.neg
  have hCcard : C.card = p - S.card := by
    rw [card_image_of_injective _ neg_injective, card_sdiff, inter_univ, card_univ, ZMod.card]
  obtain ⟨c, hc⟩ := hp
  have hcC : C = AP c C.card d := hc
  have hS_eq : S = AP (-(c + (C.card : ZMod p) * d)) S.card (-d) := by
    ext x
    constructor
    · intro hxS
      have hnx : -x ∉ C := by
        intro hmem
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hmem
        have : y = x := neg_inj.mp hyx
        exact (mem_sdiff.mp hy).2 (this ▸ hxS)
      let t := ((-x) - c) * d⁻¹
      have ht_ge : C.card ≤ t.val := by
        by_contra hlt
        push Not at hlt
        apply hnx
        rw [hcC]
        refine mem_image.mpr ⟨t.val, mem_range.mpr hlt, ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]
      have ht_lt : t.val < p := ZMod.val_lt t
      refine mem_image.mpr ⟨t.val - C.card, mem_range.mpr (by omega), ?_⟩
      have hcast : ((t.val - C.card : ℕ) : ZMod p) = t - (C.card : ZMod p) := by
        rw [Nat.cast_sub ht_ge, ZMod.natCast_zmod_val]
      rw [hcast]
      have htd : t * d = -x - c := by dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
      linear_combination -htd
    · intro hxAP
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hxAP
      have hj_lt : j < S.card := mem_range.mp hj
      by_contra hnot
      have hmem : -(-(c + (C.card : ZMod p) * d) + (j : ZMod p) * -d) ∈ AP c C.card d :=
        hcC ▸ mem_image.mpr ⟨_, mem_sdiff.mpr ⟨mem_univ _, hnot⟩, rfl⟩
      obtain ⟨i, hi, heq⟩ := mem_image.mp hmem
      have hi_lt : i < C.card := mem_range.mp hi
      have h1 : ((i : ZMod p) - ((C.card + j : ℕ) : ZMod p)) * d = 0 := by
        push_cast; linear_combination heq
      have h2 : (i : ZMod p) = ((C.card + j : ℕ) : ZMod p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
      have hi' : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt (by omega)
      have hj' : (((C.card + j : ℕ) : ZMod p)).val = C.card + j := ZMod.val_natCast_of_lt (by omega)
      have : i = C.card + j := by rw [← hi', ← hj', h2]
      omega
  exact isAP_neg_diff ⟨-(c + (C.card : ZMod p) * d), hS_eq⟩ |> fun h => by
    simpa only [neg_neg] using h

private lemma sidon_card_add {X : Finset (ZMod p)} (hp_odd : 2 < p)
    (hsid : ∀ t : ZMod p, t ≠ 0 → (X ∩ X.image (· + t)).card ≤ 1) :
    X.card * (X.card + 1) ≤ 2 * (X + X).card := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let diag : Finset (ZMod p) := X.image (fun x => x + x)
  have hdiag_sub : diag ⊆ X + X := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    exact add_mem_add hx hx
  have hdiag_card : diag.card = X.card := by
    apply card_image_of_injective
    intro x y h
    have : (2 : ZMod p) * (x - y) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
  have hfib_sum : ∑ s ∈ X + X, ((X ×ˢ X).filter fun q => q.1 + q.2 = s).card = X.card * X.card := by
    rw [← card_eq_sum_card_fiberwise (f := fun q : ZMod p × ZMod p => q.1 + q.2)
      (s := X ×ˢ X) (t := X + X) (fun q hq => add_mem_add (mem_product.mp hq).1 (mem_product.mp hq).2),
      card_product]
  have hfib_le : ∀ s ∈ X + X,
      ((X ×ˢ X).filter fun q => q.1 + q.2 = s).card ≤ if s ∈ diag then 1 else 2 := by
    intro s hs
    split_ifs with hsd
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hsd
      refine card_le_one.mpr ?_
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨hq₁p, hq₁s⟩ := mem_filter.mp hq₁
      obtain ⟨hq₂p, hq₂s⟩ := mem_filter.mp hq₂
      have huniq : ∀ u ∈ X, ∀ v ∈ X, u + v = x + x → u = x ∧ v = x := by
        intro u hu v hv huv
        by_cases hux : u = x
        · exact ⟨hux, by linear_combination huv - hux⟩
        · let t := x - u
          have ht : t ≠ 0 := sub_ne_zero.mpr (Ne.symm hux)
          have h1 : x ∈ X ∩ X.image (· + t) :=
            mem_inter.mpr ⟨hx, mem_image.mpr ⟨u, hu, by dsimp [t]; ring⟩⟩
          have h2 : v ∈ X ∩ X.image (· + t) :=
            mem_inter.mpr ⟨hv, mem_image.mpr ⟨x, hx, by dsimp [t]; linear_combination -huv⟩⟩
          have hxv : x = v := card_le_one.mp (hsid t ht) x h1 v h2
          exact (hux (by linear_combination huv + hxv)).elim
      have h1 := huniq q₁.1 (mem_product.mp hq₁p).1 q₁.2 (mem_product.mp hq₁p).2 hq₁s
      have h2 := huniq q₂.1 (mem_product.mp hq₂p).1 q₂.2 (mem_product.mp hq₂p).2 hq₂s
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
      have hsub : (X ×ˢ X).filter (fun q => q.1 + q.2 = a + b) ⊆ {(a, b), (b, a)} := by
        intro q hq
        obtain ⟨hqp, hqs⟩ := mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := mem_product.mp hqp
        by_cases hqa : q.1 = a
        · exact mem_insert.mpr (Or.inl (Prod.ext hqa (by linear_combination hqs - hqa)))
        · by_cases hqb : q.1 = b
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
              (Prod.ext hqb (by linear_combination hqs - hqb))))
          · let t := q.1 - a
            have ht : t ≠ 0 := sub_ne_zero.mpr hqa
            have h1 : q.1 ∈ X ∩ X.image (· + t) :=
              mem_inter.mpr ⟨hq1, mem_image.mpr ⟨a, ha, by dsimp [t]; ring⟩⟩
            have h2 : b ∈ X ∩ X.image (· + t) :=
              mem_inter.mpr ⟨hb, mem_image.mpr ⟨q.2, hq2, by dsimp [t]; linear_combination hqs⟩⟩
            exact (hqb (card_le_one.mp (hsid t ht) q.1 h1 b h2)).elim
      exact (card_le_card hsub).trans card_le_two
  have hsum_le := sum_le_sum hfib_le
  rw [hfib_sum] at hsum_le
  have hpart : ∑ s ∈ X + X, (if s ∈ diag then 1 else 2) + diag.card = 2 * (X + X).card := by
    have h1 : ∀ s ∈ X + X, (if s ∈ diag then 1 else 2) + (if s ∈ diag then 1 else 0) = 2 := by
      intro s _; split_ifs <;> rfl
    have h2 := sum_congr rfl h1
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, inter_eq_right.mpr hdiag_sub,
      sum_const, smul_eq_mul, mul_one] at h2
    linarith
  have hfinal : X.card * X.card + X.card ≤ 2 * (X + X).card := by
    rw [hdiag_card] at hpart
    linarith only [hsum_le, hpart]
  have hmul : X.card * (X.card + 1) = X.card * X.card + X.card := by ring
  linarith only [hfinal, hmul]

private lemma sum_inter_shift (X Y : Finset (ZMod p)) :
    ∑ t : ZMod p, (X ∩ Y.image (· + t)).card = X.card * Y.card := by
  have h1 : ∀ t : ZMod p, (X ∩ Y.image (· + t)).card =
      ∑ x ∈ X, ∑ y ∈ Y, if y + t = x then 1 else 0 := by
    intro t
    have hfilt : X ∩ Y.image (· + t) = X.filter (fun x => x ∈ Y.image (· + t)) := by
      ext x; simp
    rw [hfilt, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Y.image (· + t)
    · rw [if_pos hx]
      obtain ⟨y₀, hy₀, hxy⟩ := mem_image.mp hx
      rw [sum_eq_single y₀]
      · simp [hxy]
      · intro y _ hyne; rw [if_neg]; intro h; exact hyne (add_right_cancel (h.trans hxy.symm))
      · intro h; exact (h hy₀).elim
    · rw [if_neg hx]
      symm
      apply sum_eq_zero
      intro y hy
      rw [if_neg]
      intro h
      exact hx (mem_image.mpr ⟨y, hy, h⟩)
  simp_rw [h1]
  rw [sum_comm]
  trans ∑ x ∈ X, ∑ y ∈ Y, ∑ t : ZMod p, if y + t = x then 1 else 0
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  · trans ∑ x ∈ X, ∑ y ∈ Y, (1 : ℕ)
    · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [sum_eq_single (x - y)]
      · simp
      · intro t _ ht; rw [if_neg]; intro h; exact ht (eq_sub_of_add_eq' h)
      · intro h; exact (h (mem_univ _)).elim
    · simp

private lemma vosper_sym (hp_odd : 2 < p) :
    ∀ (a : ℕ), 2 ≤ a → ∀ (A B : Finset (ZMod p)),
      A.card = a → a ≤ B.card → a ≤ p - (A + B).card →
      (A + B).card = A.card + B.card - 1 →
      ∃ d ≠ 0, IsAP A d ∧ IsAP B d := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha2 A B hAcard haB haC hsum
    have hABlt : (A + B).card < p := by omega
    by_cases ha_two : a = 2
    · exact vosper_card_two (by omega) (by omega) hABlt hsum
    have ha3 : 3 ≤ a := by omega
    have hAne : A.Nonempty := card_pos.mp (by omega)
    let isFrag (X : Finset (ZMod p)) : Prop :=
      2 ≤ X.card ∧ (A + X).card ≤ p - 2 ∧ (A + X).card = A.card + X.card - 1
    have hBfrag : isFrag B := ⟨by omega, by omega, hsum⟩
    have hex : ∃ k, ∃ X : Finset (ZMod p), X.card = k ∧ isFrag X := ⟨B.card, B, rfl, hBfrag⟩
    let k := Nat.find hex
    obtain ⟨X, hXk, hXfrag⟩ := Nat.find_spec hex
    change X.card = k at hXk
    have hk_min : ∀ Y : Finset (ZMod p), isFrag Y → k ≤ Y.card :=
      fun Y hY => Nat.find_min' hex ⟨Y, rfl, hY⟩
    have hXne : X.Nonempty := card_pos.mp (by omega)
    let X' : Finset (ZMod p) := (univ \ (A + X)).image Neg.neg
    obtain ⟨hX'card, hAX'_eq, hAX'_card⟩ := comp_dual hAne hXne (by omega) hXfrag.2.2
    change X'.card = p - (A + X).card at hX'card
    change A + X' = (univ \ X).image Neg.neg at hAX'_eq
    change (A + X').card = A.card + X'.card - 1 at hAX'_card
    have hX'frag : isFrag X' := ⟨by omega, by rw [hAX'_card, hX'card, hXfrag.2.2]; omega, hAX'_card⟩
    have hk_le_X' : k ≤ X'.card := hk_min X' hX'frag
    by_cases hka : k < a
    · obtain ⟨d, hd, hXd, hAd⟩ := ih k hka (by omega) X A hXk (by omega)
        (by rw [add_comm]; omega) (by rw [add_comm, hXfrag.2.2]; omega)
      exact ⟨d, hd, hAd, ap_of_add_ap hd (by omega) (by omega) hAd hABlt hsum⟩
    have hak : a ≤ k := by omega
    have hsubmod : ∀ (Y : Finset (ZMod p)), isFrag Y → 2 ≤ (X ∩ Y).card →
        (A + (X ∪ Y)).card ≤ p - 2 → isFrag (X ∩ Y) := by
      intro Y hY hinter hu_le
      have hI_ne : (X ∩ Y).Nonempty := card_pos.mp (by omega)
      have hU_ne : (X ∪ Y).Nonempty := hXne.mono subset_union_left
      have hcdI := cauchy_davenport hAne hI_ne
      have hcdU := cauchy_davenport hAne hU_ne
      have hIsub : A + (X ∩ Y) ⊆ (A + X) ∩ (A + Y) :=
        subset_inter (add_subset_add_left inter_subset_left) (add_subset_add_left inter_subset_right)
      have hUeq : A + (X ∪ Y) = (A + X) ∪ (A + Y) := add_union
      have hIU := card_union_add_card_inter (A + X) (A + Y)
      have hXY := card_union_add_card_inter X Y
      have hI_le : (A + (X ∩ Y)).card ≤ ((A + X) ∩ (A + Y)).card := card_le_card hIsub
      have hI_lt : (A + (X ∩ Y)).card ≤ p - 2 :=
        (card_le_card (add_subset_add_left inter_subset_left)).trans hXfrag.2.1
      rw [← hUeq] at hIU
      refine ⟨hinter, hI_lt, ?_⟩
      omega
    have hshift_frag : ∀ (Y : Finset (ZMod p)) (t : ZMod p), isFrag Y → isFrag (Y.image (· + t)) := by
      intro Y t hY
      have hYc : (Y.image (· + t)).card = Y.card := card_image_of_injective _ (add_left_injective t)
      have hAs : A + Y.image (· + t) = (A + Y).image (· + t) := by
        ext z; simp only [mem_add, mem_image]
        constructor
        · rintro ⟨u, hu, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨u + y, ⟨u, hu, y, hy, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, y, hy, rfl⟩, rfl⟩; exact ⟨u, hu, y + t, ⟨y, hy, rfl⟩, by ring⟩
      have hAsc : (A + Y.image (· + t)).card = (A + Y).card := by
        rw [hAs, card_image_of_injective _ (add_left_injective t)]
      exact ⟨by omega, by omega, by omega⟩
    have hsid : ∀ t : ZMod p, t ≠ 0 → (X ∩ X.image (· + t)).card ≤ 1 := by
      intro t ht
      by_contra hge
      push Not at hge
      let Xt := X.image (· + t)
      have hge' : 2 ≤ (X ∩ Xt).card := hge
      have hXtf : isFrag Xt := hshift_frag X t hXfrag
      have hcdI := cauchy_davenport hAne (card_pos.mp (by omega : 0 < (X ∩ Xt).card))
      have hIsub : A + (X ∩ Xt) ⊆ (A + X) ∩ (A + Xt) :=
        subset_inter (add_subset_add_left inter_subset_left) (add_subset_add_left inter_subset_right)
      have hUeq : A + (X ∪ Xt) = (A + X) ∪ (A + Xt) := add_union
      have hIU := card_union_add_card_inter (A + X) (A + Xt)
      have hI_le : (A + (X ∩ Xt)).card ≤ ((A + X) ∩ (A + Xt)).card := card_le_card hIsub
      have hU_le : (A + (X ∪ Xt)).card ≤ p - 2 := by
        rw [hUeq]; have := hXtf.2.2; have := hXfrag.2.2
        have hXtcard : Xt.card = X.card := card_image_of_injective _ (add_left_injective t)
        omega
      have hIf := hsubmod Xt hXtf hge' hU_le
      have hlt_X : (X ∩ Xt).card < X.card := by
        apply card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨inter_subset_left, fun heq => ?_⟩
        have hsub : X ⊆ Xt := heq ▸ inter_subset_right
        have hXlt : X.card < p := by omega
        obtain ⟨x, hx, hxt⟩ := exists_step_out hXne hXlt (neg_ne_zero.mpr ht)
        have hx' := hsub hx
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hx'
        have : y = x + -t := by linear_combination hyx
        exact hxt (this ▸ hy)
      have := hk_min (X ∩ Xt) hIf
      omega
    have hX_X' : ∀ t : ZMod p, (X ∩ X'.image (· + t)).card ≤ 1 ∨ X ⊆ X'.image (· + t) := by
      intro t
      by_cases hsub : X ⊆ X'.image (· + t)
      · exact Or.inr hsub
      · left
        by_contra hge
        push Not at hge
        let Yt := X'.image (· + t)
        have hge' : 2 ≤ (X ∩ Yt).card := hge
        have hYtf : isFrag Yt := hshift_frag X' t hX'frag
        have hcdI := cauchy_davenport hAne (card_pos.mp (by omega : 0 < (X ∩ Yt).card))
        have hIsub : A + (X ∩ Yt) ⊆ (A + X) ∩ (A + Yt) :=
          subset_inter (add_subset_add_left inter_subset_left) (add_subset_add_left inter_subset_right)
        have hUeq : A + (X ∪ Yt) = (A + X) ∪ (A + Yt) := add_union
        have hIU := card_union_add_card_inter (A + X) (A + Yt)
        have hI_le : (A + (X ∩ Yt)).card ≤ ((A + X) ∩ (A + Yt)).card := card_le_card hIsub
        have hYtcard : Yt.card = X'.card := card_image_of_injective _ (add_left_injective t)
        have hU_le : (A + (X ∪ Yt)).card ≤ p - 2 := by
          rw [hUeq]; have := hYtf.2.2; have := hXfrag.2.2; omega
        have hIf := hsubmod Yt hYtf hge' hU_le
        have hlt_X : (X ∩ Yt).card < X.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,
            fun heq => hsub (heq ▸ inter_subset_right)⟩)
        have := hk_min (X ∩ Yt) hIf
        omega
    let T : Finset (ZMod p) := univ.filter fun t => X ⊆ X'.image (· + t)
    have hsum_le : X.card * X'.card ≤ p + (X.card - 1) * T.card := by
      rw [← sum_inter_shift X X']
      have hterm : ∀ t : ZMod p, (X ∩ X'.image (· + t)).card ≤ if t ∈ T then X.card else 1 := by
        intro t
        by_cases ht : t ∈ T
        · rw [if_pos ht]; exact card_le_card inter_subset_left
        · rw [if_neg ht]
          have hnot : ¬ X ⊆ X'.image (· + t) := fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)
          exact (hX_X' t).resolve_right hnot
      have h1 := sum_le_sum fun t (_ : t ∈ univ) => hterm t
      have h2 : ∑ t ∈ (univ : Finset (ZMod p)), (if t ∈ T then X.card else 1) =
          p + (X.card - 1) * T.card := by
        have hstep : ∀ t ∈ (univ : Finset (ZMod p)),
            (if t ∈ T then X.card else 1) = 1 + (if t ∈ T then X.card - 1 else 0) := by
          intro t _
          split_ifs <;> omega
        rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul,
          mul_one, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
      omega
    have hTdisj : Disjoint T (A + (X + X)) := by
      rw [disjoint_left]
      intro t htT htSum
      have hsub : X ⊆ X'.image (· + t) := (mem_filter.mp htT).2
      obtain ⟨a₀, ha₀, s, hs, rfl⟩ := mem_add.mp htSum
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_add.mp hs
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (hsub hx₁)
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      have hznot : z ∉ A + X := (mem_sdiff.mp hz).2
      have hzeq : z = a₀ + x₂ := by linear_combination -hyx
      exact hznot (hzeq ▸ add_mem_add ha₀ hx₂)
    by_cases hT0 : T.card = 0
    · rw [hT0, mul_zero, add_zero, hXk] at hsum_le
      have hM : a + k + X'.card = p + 1 := by omega
      have h3k : 3 ≤ k := by omega
      have h3X' : 3 ≤ X'.card := by omega
      have h3le : 3 * X'.card ≤ k * X'.card := Nat.mul_le_mul_right X'.card h3k
      omega
    · have hTpos : 1 ≤ T.card := Nat.pos_of_ne_zero hT0
      have hXX_card := sidon_card_add hp_odd hsid
      have hAXX_le : (A + (X + X)).card ≤ p - T.card := by
        have h1 := card_union_of_disjoint hTdisj
        have h2 : (T ∪ (A + (X + X))).card ≤ p := by
          simpa [ZMod.card] using card_le_univ (T ∪ (A + (X + X)))
        omega
      have hcdAXX := cauchy_davenport hAne (hXne.add hXne)
      have hAXX_ge : A.card + (X + X).card - 1 ≤ (A + (X + X)).card := by omega
      have h2T : 2 * T.card + k * (k + 1) + 2 * a ≤ 2 * p + 2 := by
        rw [hXk] at hXX_card
        have h1 : 2 * a + 2 * (X + X).card ≤ 2 * (A + (X + X)).card + 2 := by omega
        have h2 : 2 * (A + (X + X)).card + 2 * T.card ≤ 2 * p := by omega
        linarith only [hXX_card, h1, h2]
      have hM : a + k + X'.card = p + 1 := by omega
      have h3k : 3 ≤ k := by omega
      have hsum_z : (k : ℤ) * (X'.card : ℤ) ≤ (p : ℤ) + ((k : ℤ) - 1) * (T.card : ℤ) := by
        rw [hXk] at hsum_le
        have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
        have hz := Int.ofNat_le.mpr hsum_le
        push_cast at hz
        rw [hcast] at hz
        exact hz
      have h2T_z : 2 * (T.card : ℤ) + (k : ℤ) * ((k : ℤ) + 1) + 2 * (a : ℤ) ≤ 2 * (p : ℤ) + 2 := by
        have hz := Int.ofNat_le.mpr h2T
        push_cast at hz
        exact hz
      have hM_z : (a : ℤ) + (k : ℤ) + (X'.card : ℤ) = (p : ℤ) + 1 := by
        have hz := congrArg (Nat.cast (R := ℤ)) hM
        push_cast at hz
        exact hz
      have hkz : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast h3k
      have hakz : (a : ℤ) ≤ (k : ℤ) := by exact_mod_cast hak
      have h1 : 2 * (k : ℤ) * (X'.card : ℤ) ≤ 2 * (p : ℤ) + ((k : ℤ) - 1) * (2 * (T.card : ℤ)) := by
        linarith only [hsum_z]
      have h2 : ((k : ℤ) - 1) * (2 * (T.card : ℤ)) ≤
          ((k : ℤ) - 1) * (2 * (p : ℤ) + 2 - 2 * (a : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2T_z]) (by linarith only [hkz])
      have h3 : 2 * (k : ℤ) * ((p : ℤ) + 1 - (a : ℤ) - (k : ℤ)) ≤
          2 * (p : ℤ) + ((k : ℤ) - 1) * (2 * (p : ℤ) + 2 - 2 * (a : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) := by
        have hX'e : (X'.card : ℤ) = (p : ℤ) + 1 - (a : ℤ) - (k : ℤ) := by linarith only [hM_z]
        rw [hX'e] at h1
        linarith only [h1, h2]
      have hident : 2 * (k : ℤ) * ((p : ℤ) + 1 - (a : ℤ) - (k : ℤ)) -
          (2 * (p : ℤ) + ((k : ℤ) - 1) * (2 * (p : ℤ) + 2 - 2 * (a : ℤ) - (k : ℤ) * ((k : ℤ) + 1))) =
          ((k : ℤ) - 3) * ((k : ℤ) ^ 2 + (k : ℤ)) + 2 * ((k : ℤ) - (a : ℤ)) + 2 := by ring
      have hpos1 : (0 : ℤ) ≤ ((k : ℤ) - 3) * ((k : ℤ) ^ 2 + (k : ℤ)) :=
        mul_nonneg (by linarith only [hkz]) (by positivity)
      linarith only [h3, hident, hpos1, hakz]

theorem vosper (hp_odd : 2 < p) {A B : Finset (ZMod p)}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hle : (A + B).card ≤ p - 2)
    (heq : (A + B).card = A.card + B.card - 1) :
    ∃ d ≠ 0, IsAP A d ∧ IsAP B d := by
  let C := (univ \ (A + B)).image Neg.neg
  have hCcard : C.card = p - (A + B).card := by
    rw [card_image_of_injective _ neg_injective, card_sdiff, inter_univ, card_univ, ZMod.card]
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  by_cases hAB : A.card ≤ B.card ∧ A.card ≤ C.card
  · exact vosper_sym hp_odd A.card hA A B rfl hAB.1 (by omega) heq
  · by_cases hBA : B.card ≤ A.card ∧ B.card ≤ C.card
    · obtain ⟨d, hd, hBd, hAd⟩ :=
        vosper_sym hp_odd B.card hB B A rfl hBA.1 (by rw [add_comm]; omega) (by rw [add_comm]; omega)
      exact ⟨d, hd, hAd, hBd⟩
    · have hCmin : C.card ≤ A.card ∧ C.card ≤ B.card := by omega
      obtain ⟨_, hAC_eq, hAC_card⟩ := comp_dual hAne hBne (by omega) heq
      have hCA_card : (C + A).card = C.card + A.card - 1 := by
        rw [add_comm, hAC_card, add_comm A.card]
      have hCA_comp : C.card ≤ p - (C + A).card := by rw [hCA_card]; omega
      obtain ⟨d, hd, hCd, hAd⟩ := vosper_sym hp_odd C.card (by omega) C A rfl hCmin.1 hCA_comp hCA_card
      exact ⟨d, hd, hAd, ap_of_add_ap hd hA (by omega) hAd (by omega) heq⟩

/-- Mean of a proper nonempty subset of `ZMod p`. -/
def mean (A : Finset (ZMod p)) : ZMod p :=
  (A.card : ZMod p)⁻¹ * ∑ x ∈ A, x

lemma cast_card_ne_zero {A : Finset (ZMod p)} (hA : A.Nonempty) (hlt : A.card < p) :
    (A.card : ZMod p) ≠ 0 := by
  intro h
  have hdvd := (ZMod.natCast_eq_zero_iff A.card p).mp h
  have hpos := card_pos.mpr hA
  have := Nat.le_of_dvd hpos hdvd
  omega

lemma sum_AP {a d : ZMod p} {k : ℕ} (hd : d ≠ 0) (hk : k ≤ p) :
    2 * ∑ x ∈ AP a k d, x = (k : ZMod p) * (2 * a + ((k : ZMod p) - 1) * d) := by
  unfold AP
  rw [sum_image]
  · have hsum_id : ∀ n : ℕ, 2 * ∑ i ∈ range n, (i : ZMod p) = (n : ZMod p) * ((n : ZMod p) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih]
        push_cast; ring
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, mul_add]
    have h2 := hsum_id k
    linear_combination h2 * d
  · intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h1 : ((i : ZMod p) - (j : ZMod p)) * d = 0 := by linear_combination h
    have h2 : (i : ZMod p) = (j : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
    have hi' : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt (lt_of_lt_of_le hi hk)
    have hj' : ((j : ZMod p)).val = j := ZMod.val_natCast_of_lt (lt_of_lt_of_le hj hk)
    rw [← hi', ← hj', h2]

lemma two_mul_mean_AP {a d : ZMod p} {k : ℕ} (hd : d ≠ 0) (hk1 : 1 ≤ k) (hklt : k < p) :
    2 * mean (AP a k d) = 2 * a + ((k : ZMod p) - 1) * d := by
  unfold mean
  rw [card_AP hd hklt.le]
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h)
    omega
  have hs := sum_AP (p := p) (a := a) (d := d) (k := k) hd hklt.le
  calc 2 * ((k : ZMod p)⁻¹ * ∑ x ∈ AP a k d, x)
      = (k : ZMod p)⁻¹ * (2 * ∑ x ∈ AP a k d, x) := by ring
    _ = (k : ZMod p)⁻¹ * ((k : ZMod p) * (2 * a + ((k : ZMod p) - 1) * d)) := by rw [hs]
    _ = 2 * a + ((k : ZMod p) - 1) * d := by rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

lemma sum_univ_zmod (hp_odd : 2 < p) : ∑ x : ZMod p, x = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    omega
  have hneg : ∑ x : ZMod p, (-x) = ∑ x : ZMod p, x :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) id
  rw [sum_neg_distrib] at hneg
  have : (2 : ZMod p) * ∑ x : ZMod p, x = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp this).resolve_left h2ne

lemma mean_add_of_minimal (hp_odd : 2 < p) {X Y : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hlt : (X + Y).card < p) (heq : (X + Y).card = X.card + Y.card - 1) :
    mean (X + Y) = mean X + mean Y := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    omega
  by_cases hX1 : X.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hX1
    have hadd : ({x} : Finset (ZMod p)) + Y = Y.image (· + x) := by
      ext z; simp only [mem_add, mem_singleton, mem_image]
      constructor
      · rintro ⟨_, rfl, y, hy, rfl⟩; exact ⟨y, hy, add_comm _ _⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨x, rfl, y, hy, add_comm _ _⟩
    have hYlt : Y.card < p := by
      have := card_add_ge_right (A := ({x} : Finset (ZMod p))) (B := Y) hX; omega
    have hY0 : (Y.card : ZMod p) ≠ 0 := cast_card_ne_zero hY hYlt
    rw [hadd]
    unfold mean
    rw [card_image_of_injective _ (add_left_injective x), sum_image (fun _ _ _ _ h => add_right_cancel h),
      sum_add_distrib, sum_const, nsmul_eq_mul, card_singleton, Nat.cast_one, inv_one, one_mul,
      sum_singleton]
    field_simp [hY0]
    ring
  by_cases hY1 : Y.card = 1
  · obtain ⟨y, rfl⟩ := card_eq_one.mp hY1
    have hadd : X + ({y} : Finset (ZMod p)) = X.image (· + y) := by
      ext z; simp only [mem_add, mem_singleton, mem_image]
      constructor
      · rintro ⟨x, hx, _, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, y, rfl, rfl⟩
    have hXlt : X.card < p := by
      have := card_add_ge_left (A := X) hY; omega
    have hX0 : (X.card : ZMod p) ≠ 0 := cast_card_ne_zero hX hXlt
    rw [hadd]
    unfold mean
    rw [card_image_of_injective _ (add_left_injective y), sum_image (fun _ _ _ _ h => add_right_cancel h),
      sum_add_distrib, sum_const, nsmul_eq_mul, card_singleton, Nat.cast_one, inv_one, one_mul,
      sum_singleton]
    field_simp [hX0]
  have hX2 : 2 ≤ X.card := by have := card_pos.mpr hX; omega
  have hY2 : 2 ≤ Y.card := by have := card_pos.mpr hY; omega
  by_cases hp1 : (X + Y).card = p - 1
  · have hc : (univ \ (X + Y)).card = 1 := by
      rw [card_sdiff, inter_univ, card_univ, ZMod.card]; omega
    obtain ⟨z, hz⟩ := card_eq_one.mp hc
    have hXY_eq : X + Y = univ.erase z := by
      ext w
      constructor
      · intro hw
        refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
        rw [h] at hw
        have : z ∈ univ \ (X + Y) := by rw [hz]; exact mem_singleton_self z
        exact (mem_sdiff.mp this).2 hw
      · intro hw
        by_contra hnot
        have : w ∈ univ \ (X + Y) := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
        rw [hz] at this
        exact (mem_erase.mp hw).1 (mem_singleton.mp this)
    have hY_eq : Y = univ \ (X.image fun x => z - x) := by
      have hsub : Y ⊆ univ \ (X.image fun x => z - x) := by
        intro y hy
        refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
        obtain ⟨x, hx, hxy⟩ := mem_image.mp hmem
        have hzmem : z ∈ X + Y := by
          have : z = x + y := by linear_combination hxy
          exact this ▸ add_mem_add hx hy
        rw [hXY_eq] at hzmem
        exact (mem_erase.mp hzmem).1 rfl
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_sdiff, inter_univ, card_univ, ZMod.card,
        card_image_of_injective _ (fun a b h => sub_right_inj.mp h)]
      omega
    have hsum_univ := sum_univ_zmod hp_odd
    have hsum_XY : ∑ w ∈ X + Y, w = -z := by
      rw [hXY_eq]
      have := add_sum_erase univ (fun w : ZMod p => w) (mem_univ z)
      linear_combination this + hsum_univ
    have hsum_Y : ∑ y ∈ Y, y = -(X.card : ZMod p) * z + ∑ x ∈ X, x := by
      rw [hY_eq]
      have h1 := sum_sdiff (s₁ := X.image fun x => z - x) (s₂ := univ) (f := fun w : ZMod p => w)
        (subset_univ _)
      rw [hsum_univ, sum_image (fun a _ b _ h => sub_right_inj.mp h), sum_sub_distrib,
        sum_const, nsmul_eq_mul] at h1
      linear_combination h1
    have hXlt : X.card < p := by omega
    have hYlt : Y.card < p := by omega
    have hX0 : (X.card : ZMod p) ≠ 0 := cast_card_ne_zero hX hXlt
    have hY0 : (Y.card : ZMod p) ≠ 0 := cast_card_ne_zero hY hYlt
    have hXY0 : ((X + Y).card : ZMod p) ≠ 0 := cast_card_ne_zero (hX.add hY) hlt
    have hXYcast : ((X + Y).card : ZMod p) = -1 := by
      rw [hp1, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hYcast : (Y.card : ZMod p) = -(X.card : ZMod p) := by
      have : X.card + Y.card = p := by omega
      have h := congrArg (Nat.cast (R := ZMod p)) this
      rw [Nat.cast_add, ZMod.natCast_self] at h
      linear_combination h
    unfold mean
    rw [hsum_XY, hsum_Y, hXYcast]
    field_simp [hX0, hY0]
    rw [hYcast]
    ring
  · obtain ⟨d, hd, ⟨a, ha⟩, ⟨b, hb⟩⟩ := vosper hp_odd hX2 hY2 (by omega) heq
    have hXlt : X.card < p := by omega
    have hYlt : Y.card < p := by omega
    have hsum_eq : X + Y = AP (a + b) (X.card + Y.card - 1) d := by
      conv_lhs => rw [ha, hb]
      exact isAP_add_AP (by omega) (by omega)
    have h1 := two_mul_mean_AP (a := a) (k := X.card) hd (by omega : 1 ≤ X.card) hXlt
    have h2 := two_mul_mean_AP (a := b) (k := Y.card) hd (by omega : 1 ≤ Y.card) hYlt
    have h3 := two_mul_mean_AP (a := a + b) (k := X.card + Y.card - 1) hd (by omega : 1 ≤ X.card + Y.card - 1) (by omega)
    rw [← ha] at h1
    rw [← hb] at h2
    rw [← hsum_eq] at h3
    have hcast : ((X.card + Y.card - 1 : ℕ) : ZMod p) = (X.card : ZMod p) + (Y.card : ZMod p) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast] at h3
    have h2eq : (2 : ZMod p) * (mean (X + Y) - (mean X + mean Y)) = 0 := by
      linear_combination h3 - h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2ne)

lemma ap_diff_unique {X : Finset (ZMod p)} {d₁ d₂ : ZMod p}
    (hk2 : 2 ≤ X.card) (hkp : X.card ≤ p - 2)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (h1 : IsAP X d₁) (h2 : IsAP X d₂) :
    d₂ = d₁ ∨ d₂ = -d₁ := by
  obtain ⟨a, ha⟩ := h1
  let j := (d₂ * d₁⁻¹).val
  have hj_lt : j < p := ZMod.val_lt _
  have hj_eq : (j : ZMod p) * d₁ = d₂ := by
    dsimp [j]; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd₁, mul_one]
  have hj_ne0 : j ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero, zero_mul] at hj_eq; exact hd₂ hj_eq.symm
  have hoverlap : (X ∩ X.image (· + d₂)).card = X.card - 1 := by
    obtain ⟨b, hb⟩ := h2
    have hs : (X.image (· + d₂) \ X).card = 1 := by
      rw [hb]
      have hset : (AP b X.card d₂).image (· + d₂) \ AP b X.card d₂ =
          {b + (X.card : ZMod p) * d₂} := by
        ext z
        simp only [mem_sdiff, mem_image, AP, mem_range, mem_singleton]
        constructor
        · rintro ⟨⟨_, ⟨i, hi, rfl⟩, rfl⟩, hnot⟩
          by_cases hil : i + 1 < X.card
          · exact (hnot ⟨i + 1, hil, by push_cast; ring⟩).elim
          · have hi_eq : i + 1 = X.card := by omega
            have : b + (i : ZMod p) * d₂ + d₂ = b + ((i + 1 : ℕ) : ZMod p) * d₂ := by push_cast; ring
            rw [this, hi_eq]
        · rintro rfl
          refine ⟨⟨b + ((X.card - 1 : ℕ) : ZMod p) * d₂, ⟨X.card - 1, by omega, rfl⟩, ?_⟩, ?_⟩
          · rw [Nat.cast_sub (by omega)]; push_cast; ring
          · rintro ⟨i, hi, heq⟩
            have h0 : ((i : ZMod p) - (X.card : ZMod p)) * d₂ = 0 := by linear_combination heq
            have h0' := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd₂)
            have hi' : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt (by omega)
            have hk' : ((X.card : ZMod p)).val = X.card := ZMod.val_natCast_of_lt (by omega)
            have : i = X.card := by rw [← hi', ← hk', h0']
            omega
      rw [hset, card_singleton]
    have hcard := card_sdiff_add_card_inter (X.image (· + d₂)) X
    rw [inter_comm, card_image_of_injective _ (add_left_injective d₂), hs] at hcard
    omega
  have hcount : (X ∩ X.image (· + d₂)).card =
      ((range X.card).filter fun i => j ≤ i ∨ i + p - j < X.card).card := by
    conv_lhs => rw [ha]
    refine card_bij (fun z _ => ((z - a) * d₁⁻¹).val) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
      dsimp only [AP] at hz1 hz2
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz1
      obtain ⟨u, hu, hzr⟩ := mem_image.mp hz2
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hu
      have hi_lt : i < X.card := mem_range.mp hi
      have hr_lt : r < X.card := mem_range.mp hr
      have hval : ((a + (i : ZMod p) * d₁ - a) * d₁⁻¹).val = i := by
        rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hd₁, mul_one,
          ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      refine mem_filter.mpr ⟨hi, ?_⟩
      have heq : (i : ZMod p) = ((r + j : ℕ) : ZMod p) := by
        have h0 : ((i : ZMod p) - ((r + j : ℕ) : ZMod p)) * d₁ = 0 := by
          push_cast; linear_combination -hzr - hj_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd₁)
      have hmod : i % p = (r + j) % p := by
        have hi' := ZMod.val_natCast (n := p) i
        have hrj' := ZMod.val_natCast (n := p) (r + j)
        rw [← hi', ← hrj', heq]
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      by_cases hrj : r + j < p
      · rw [Nat.mod_eq_of_lt hrj] at hmod; left; omega
      · have : (r + j) % p = r + j - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod; right; omega
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := (mem_inter.mp hz₁).1
      have h2 := (mem_inter.mp hz₂).1
      dsimp only [AP] at h1 h2
      obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp h1
      obtain ⟨i₂, hi₂, rfl⟩ := mem_image.mp h2
      have hi₁_lt : i₁ < X.card := mem_range.mp hi₁
      have hi₂_lt : i₂ < X.card := mem_range.mp hi₂
      have hv1 : ((a + (i₁ : ZMod p) * d₁ - a) * d₁⁻¹).val = i₁ := by
        rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hd₁, mul_one,
          ZMod.val_natCast_of_lt (by omega)]
      have hv2 : ((a + (i₂ : ZMod p) * d₁ - a) * d₁⁻¹).val = i₂ := by
        rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hd₁, mul_one,
          ZMod.val_natCast_of_lt (by omega)]
      rw [hv1, hv2] at h
      rw [h]
    · intro i hi
      obtain ⟨hir, hcond⟩ := mem_filter.mp hi
      have hi_lt : i < X.card := mem_range.mp hir
      refine ⟨a + (i : ZMod p) * d₁, mem_inter.mpr ⟨mem_image.mpr ⟨i, hir, rfl⟩, ?_⟩, ?_⟩
      · rcases hcond with hge | hwrap
        · refine mem_image.mpr ⟨a + ((i - j : ℕ) : ZMod p) * d₁,
            mem_image.mpr ⟨i - j, mem_range.mpr (by omega), rfl⟩, ?_⟩
          rw [Nat.cast_sub hge, ← hj_eq]; ring
        · refine mem_image.mpr ⟨a + ((i + p - j : ℕ) : ZMod p) * d₁,
            mem_image.mpr ⟨i + p - j, mem_range.mpr hwrap, rfl⟩, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ← hj_eq]; ring
      · rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hd₁, mul_one,
          ZMod.val_natCast_of_lt (by omega)]
  have hsplit : (range X.card).filter (fun i => j ≤ i ∨ i + p - j < X.card) =
      (range X.card).filter (fun i => j ≤ i) ∪ (range X.card).filter (fun i => i + p - j < X.card) := by
    ext i; simp only [mem_filter, mem_union]; tauto
  have hdisj : Disjoint ((range X.card).filter fun i => j ≤ i)
      ((range X.card).filter fun i => i + p - j < X.card) := by
    rw [disjoint_left]
    intro i h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hc1 : ((range X.card).filter fun i => j ≤ i).card = X.card - j := by
    have : (range X.card).filter (fun i => j ≤ i) = (range (X.card - j)).image (· + j) := by
      ext i
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hi, hge⟩; exact ⟨i - j, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [this, card_image_of_injective _ (add_left_injective j), card_range]
  have hc2 : ((range X.card).filter fun i => i + p - j < X.card).card = X.card - (p - j) := by
    have : (range X.card).filter (fun i => i + p - j < X.card) = range (X.card - (p - j)) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
  have hcard_eq : (X.card - j) + (X.card - (p - j)) = X.card - 1 := by
    rw [hsplit, card_union_of_disjoint hdisj, hc1, hc2] at hcount
    omega
  by_cases hj1 : j = 1
  · left; rw [← hj_eq, hj1, Nat.cast_one, one_mul]
  by_cases hjp : j = p - 1
  · right
    rw [← hj_eq, hjp, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    ring
  omega

lemma ap_eq_of_card_diff_mean (hp_odd : 2 < p) {X Y : Finset (ZMod p)} {d : ZMod p}
    (hd : d ≠ 0) (hX : X.Nonempty) (hXlt : X.card < p)
    (hcard : X.card = Y.card) (h1 : IsAP X d) (h2 : IsAP Y d) (hmean : mean X = mean Y) :
    X = Y := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    omega
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hm1 := two_mul_mean_AP (a := a) (k := X.card) hd (card_pos.mpr hX) hXlt
  have hm2 := two_mul_mean_AP (a := b) (k := Y.card) hd (by rw [← hcard]; exact card_pos.mpr hX) (by omega)
  rw [← ha] at hm1
  rw [← hb] at hm2
  have h2ab : (2 : ZMod p) * (a - b) = 0 := by
    rw [hcard, hmean] at hm1
    linear_combination hm2 - hm1
  have hab : a = b := sub_eq_zero.mp ((mul_eq_zero.mp h2ab).resolve_left h2ne)
  rw [ha, hb, hab, hcard]

end ZModAdditive

section GapHelpers

variable {p : ℕ} [Fact p.Prime]

def gapSum (L : List (Finset (ZMod p))) : Finset (ZMod p) :=
  L.foldr (· + ·) {0}

def gapWeight (L : List (Finset (ZMod p))) : ℕ :=
  (L.map wt).sum

def gapMeans (L : List (Finset (ZMod p))) : ZMod p :=
  (L.map mean).sum

def gapNonempty (L : List (Finset (ZMod p))) : Prop :=
  ∀ A ∈ L, A.Nonempty

lemma gapSum_nil : gapSum (p := p) [] = {0} := rfl

lemma gapSum_cons (A : Finset (ZMod p)) (L : List (Finset (ZMod p))) :
    gapSum (A :: L) = A + gapSum L := rfl

lemma add_singleton_zero (A : Finset (ZMod p)) : A + {0} = A := by
  ext z; simp [mem_add]

lemma singleton_zero_add (A : Finset (ZMod p)) : {0} + A = A := by
  ext z; simp [mem_add]

lemma gapSum_singleton (A : Finset (ZMod p)) : gapSum [A] = A := by
  simp [gapSum, add_singleton_zero]

lemma gapSum_append (L₁ L₂ : List (Finset (ZMod p))) :
    gapSum (L₁ ++ L₂) = gapSum L₁ + gapSum L₂ := by
  induction L₁ with
  | nil => simp [gapSum, singleton_zero_add]
  | cons A L₁ ih => rw [List.cons_append, gapSum_cons, ih, gapSum_cons, add_assoc]

lemma gapSum_perm {L₁ L₂ : List (Finset (ZMod p))} (h : L₁.Perm L₂) :
    gapSum L₁ = gapSum L₂ := by
  induction h with
  | nil => rfl
  | cons A _ ih => simp [gapSum_cons, ih]
  | swap A B L => simp only [gapSum_cons, ← add_assoc, add_comm A B]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma gapWeight_nil : gapWeight (p := p) [] = 0 := rfl

lemma gapWeight_cons (A : Finset (ZMod p)) (L : List (Finset (ZMod p))) :
    gapWeight (A :: L) = wt A + gapWeight L := rfl

lemma gapWeight_append (L₁ L₂ : List (Finset (ZMod p))) :
    gapWeight (L₁ ++ L₂) = gapWeight L₁ + gapWeight L₂ := by
  simp [gapWeight]

lemma gapWeight_perm {L₁ L₂ : List (Finset (ZMod p))} (h : L₁.Perm L₂) :
    gapWeight L₁ = gapWeight L₂ :=
  (h.map wt).sum_eq

lemma gapMeans_nil : gapMeans (p := p) [] = 0 := rfl

lemma gapMeans_cons (A : Finset (ZMod p)) (L : List (Finset (ZMod p))) :
    gapMeans (A :: L) = mean A + gapMeans L := rfl

lemma gapMeans_append (L₁ L₂ : List (Finset (ZMod p))) :
    gapMeans (L₁ ++ L₂) = gapMeans L₁ + gapMeans L₂ := by
  simp [gapMeans]

lemma gapNonempty_append {L₁ L₂ : List (Finset (ZMod p))} :
    gapNonempty (L₁ ++ L₂) ↔ gapNonempty L₁ ∧ gapNonempty L₂ := by
  simp [gapNonempty, or_imp, forall_and]

lemma gapSum_nonempty {L : List (Finset (ZMod p))} (hL : gapNonempty L) :
    (gapSum L).Nonempty := by
  induction L with
  | nil => exact singleton_nonempty 0
  | cons A L ih =>
    rw [gapSum_cons]
    exact (hL A (List.mem_cons_self ..)).add (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))

lemma wt_gapSum_ge {L : List (Finset (ZMod p))} (hL : gapNonempty L) :
    min (p - 1) (gapWeight L) ≤ wt (gapSum L) := by
  induction L with
  | nil => simp [gapSum, gapWeight, wt]
  | cons A L ih =>
    have hA : A.Nonempty := hL A (List.mem_cons_self ..)
    have hL' : gapNonempty L := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have h1 := wt_add_ge hA (gapSum_nonempty hL')
    have h2 := ih hL'
    rw [gapSum_cons, gapWeight_cons]
    omega

lemma mean_singleton (x : ZMod p) : mean ({x} : Finset (ZMod p)) = x := by
  simp [mean]

lemma mean_add_singleton (hp_odd : 2 < p) {A : Finset (ZMod p)} (x : ZMod p)
    (hA : A.Nonempty) (hAlt : A.card < p) :
    mean ({x} + A) = x + mean A := by
  have hadd : ({x} : Finset (ZMod p)) + A = A.image (· + x) := by
    ext z; simp only [mem_add, mem_singleton, mem_image]
    constructor
    · rintro ⟨_, rfl, a, ha, rfl⟩; exact ⟨a, ha, add_comm _ _⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨x, rfl, a, ha, add_comm _ _⟩
  have hcard : (({x} : Finset (ZMod p)) + A).card = A.card := by
    rw [hadd, card_image_of_injective _ (add_left_injective x)]
  have hm := mean_add_of_minimal hp_odd (singleton_nonempty x) hA (by omega)
    (by rw [hcard, card_singleton]; omega)
  rwa [mean_singleton] at hm

lemma mean_gapSum_of_minimal (hp_odd : 2 < p) {L : List (Finset (ZMod p))}
    (hL : gapNonempty L) (hlt : (gapSum L).card < p) (hmin : wt (gapSum L) = gapWeight L) :
    mean (gapSum L) = gapMeans L := by
  induction L with
  | nil => simp [gapSum, gapMeans, mean]
  | cons A L ih =>
    have hA : A.Nonempty := hL A (List.mem_cons_self ..)
    have hL' : gapNonempty L := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have hS : (gapSum L).Nonempty := gapSum_nonempty hL'
    have h1 := wt_add_ge hA hS
    have h2 := wt_gapSum_ge hL'
    rw [gapSum_cons] at hlt hmin ⊢
    rw [gapWeight_cons] at hmin
    have ha_pos := card_pos.mpr hA
    have hs_pos := card_pos.mpr hS
    have hab_pos := card_pos.mpr (hA.add hS)
    have hwt_lt : wt (A + gapSum L) < p - 1 := by unfold wt; omega
    have hwt_L : wt (gapSum L) = gapWeight L := by omega
    have hcard_L : (gapSum L).card < p := by unfold wt at hmin hwt_L hwt_lt; omega
    have hcard_eq : (A + gapSum L).card = A.card + (gapSum L).card - 1 := by
      unfold wt at hmin hwt_L; omega
    rw [mean_add_of_minimal hp_odd hA hS hlt hcard_eq, ih hL' hcard_L hwt_L, gapMeans_cons]

lemma isAP_singleton (x d : ZMod p) : IsAP ({x} : Finset (ZMod p)) d := by
  refine ⟨x, ?_⟩
  ext z
  simp only [card_singleton, AP, mem_image, mem_range, Nat.lt_one_iff, mem_singleton]
  constructor
  · rintro rfl; exact ⟨0, rfl, by simp⟩
  · rintro ⟨_, rfl, rfl⟩; simp

lemma isAP_add_singleton_left {A : Finset (ZMod p)} {x d : ZMod p} (hA : IsAP A d) :
    IsAP ({x} + A) d := by
  obtain ⟨a, ha⟩ := hA
  have hadd : ({x} : Finset (ZMod p)) + A = A.image (· + x) := by
    ext z; simp only [mem_add, mem_singleton, mem_image]
    constructor
    · rintro ⟨_, rfl, u, hu, rfl⟩; exact ⟨u, hu, add_comm _ _⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨x, rfl, u, hu, add_comm _ _⟩
  refine ⟨x + a, ?_⟩
  rw [hadd, card_image_of_injective _ (add_left_injective x)]
  conv_lhs => rw [ha]
  ext z
  simp only [AP, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by ring⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨a + (i : ZMod p) * d, ⟨i, hi, rfl⟩, by ring⟩

lemma isAP_add_singleton_right {A : Finset (ZMod p)} {x d : ZMod p} (hA : IsAP A d) :
    IsAP (A + {x}) d := by
  rw [add_comm]; exact isAP_add_singleton_left hA

lemma isAP_of_add_singleton_left {A : Finset (ZMod p)} {x d : ZMod p} (hA : IsAP ({x} + A) d) :
    IsAP A d := by
  have heq : A = {-x} + ({x} + A) := by
    ext z; simp only [mem_add, mem_singleton]
    constructor
    · intro hz; exact ⟨-x, rfl, x + z, ⟨x, rfl, z, hz, rfl⟩, by ring⟩
    · rintro ⟨_, rfl, _, ⟨_, rfl, u, hu, rfl⟩, rfl⟩; simpa using hu
  rw [heq]
  exact isAP_add_singleton_left hA

lemma isAP_of_add_singleton_right {A : Finset (ZMod p)} {x d : ZMod p} (hA : IsAP (A + {x}) d) :
    IsAP A d := by
  rw [add_comm] at hA
  exact isAP_of_add_singleton_left hA

def scaleSet (u : ZMod p) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.image (u * ·)

lemma scaleSet_nonempty {u : ZMod p} {A : Finset (ZMod p)} (hA : A.Nonempty) :
    (scaleSet u A).Nonempty := hA.image _

lemma card_scaleSet {u : ZMod p} (hu : u ≠ 0) (A : Finset (ZMod p)) :
    (scaleSet u A).card = A.card :=
  card_image_of_injective A (mul_right_injective₀ hu)

lemma wt_scaleSet {u : ZMod p} (hu : u ≠ 0) (A : Finset (ZMod p)) :
    wt (scaleSet u A) = wt A := by
  simp [wt, card_scaleSet hu]

lemma scaleSet_add (u : ZMod p) (A B : Finset (ZMod p)) :
    scaleSet u (A + B) = scaleSet u A + scaleSet u B := by
  ext z
  simp only [scaleSet, mem_image, mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨u * a, ⟨a, ha, rfl⟩, u * b, ⟨b, hb, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩

lemma scaleSet_scaleSet (u v : ZMod p) (A : Finset (ZMod p)) :
    scaleSet u (scaleSet v A) = scaleSet (u * v) A := by
  ext z
  simp only [scaleSet, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨v * a, ⟨a, ha, rfl⟩, by ring⟩

lemma scaleSet_zero_singleton (u : ZMod p) :
    scaleSet u ({0} : Finset (ZMod p)) = {0} := by
  simp [scaleSet]

inductive HasWeightedSum : List (Finset (ZMod p)) → Finset (ZMod p) → Prop
  | nil : HasWeightedSum [] {0}
  | cons {u : ZMod p} {A S : Finset (ZMod p)} {Ls : List (Finset (ZMod p))} :
      u ≠ 0 → HasWeightedSum Ls S → HasWeightedSum (A :: Ls) (scaleSet u A + S)

lemma HasWeightedSum.scale {u : ZMod p} (hu : u ≠ 0) {Ls : List (Finset (ZMod p))}
    {S : Finset (ZMod p)} (h : HasWeightedSum Ls S) :
    HasWeightedSum Ls (scaleSet u S) := by
  induction h with
  | nil => rw [scaleSet_zero_singleton]; exact .nil
  | cons hv _ ih =>
    rw [scaleSet_add, scaleSet_scaleSet]
    exact .cons (mul_ne_zero hu hv) ih

lemma HasWeightedSum.append {L₁ L₂ : List (Finset (ZMod p))} {S₁ S₂ : Finset (ZMod p)}
    (h₁ : HasWeightedSum L₁ S₁) (h₂ : HasWeightedSum L₂ S₂) :
    HasWeightedSum (L₁ ++ L₂) (S₁ + S₂) := by
  induction h₁ with
  | nil => simpa [singleton_zero_add] using h₂
  | cons hu _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons hu ih

lemma HasWeightedSum.of_gapSum {u : ZMod p} (hu : u ≠ 0) (L : List (Finset (ZMod p))) :
    HasWeightedSum L (scaleSet u (gapSum L)) := by
  induction L with
  | nil => rw [gapSum_nil, scaleSet_zero_singleton]; exact .nil
  | cons A L ih =>
    rw [gapSum_cons, scaleSet_add]
    exact .cons hu ih

lemma HasWeightedSum.nonempty {Ls : List (Finset (ZMod p))} {S : Finset (ZMod p)}
    (hL : gapNonempty Ls) (h : HasWeightedSum Ls S) : S.Nonempty := by
  induction h with
  | nil => exact singleton_nonempty 0
  | cons _ _ ih =>
    exact (scaleSet_nonempty (hL _ (List.mem_cons_self ..))).add
      (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))

lemma HasWeightedSum.wt_ge {Ls : List (Finset (ZMod p))} {S : Finset (ZMod p)}
    (hL : gapNonempty Ls) (h : HasWeightedSum Ls S) :
    min (p - 1) (gapWeight Ls) ≤ wt S := by
  induction h with
  | nil => simp [gapWeight, wt]
  | cons hu hrest ih =>
    rename_i u A S' Ls'
    have hA : A.Nonempty := hL A (List.mem_cons_self ..)
    have hLs' : gapNonempty Ls' := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    have h1 := wt_add_ge (scaleSet_nonempty (u := u) hA) (hrest.nonempty hLs')
    have h2 := ih hLs'
    rw [wt_scaleSet hu] at h1
    rw [gapWeight_cons]
    omega

end GapHelpers

section CircleTheory

variable {G : Type*} [Group G] {K : Subgroup G} {p : ℕ} [Fact p.Prime]

abbrev Entry (G : Type*) (p : ℕ) := G × List (Finset (ZMod p))

def allGaps (W : List (Entry G p)) : List (Finset (ZMod p)) :=
  (W.map Prod.snd).flatten

def intervalGaps (U : List (Entry G p)) : List (Finset (ZMod p)) :=
  (U.dropLast.map Prod.snd).flatten

def lastGap (U : List (Entry G p)) : List (Finset (ZMod p)) :=
  match U.getLast? with
  | some e => e.2
  | none => []

def allSum (W : List (Entry G p)) : Finset (ZMod p) := gapSum (allGaps W)
def totalWeight (W : List (Entry G p)) : ℕ := gapWeight (allGaps W)
def intervalSum (U : List (Entry G p)) : Finset (ZMod p) := gapSum (intervalGaps U)
def intervalWeight (U : List (Entry G p)) : ℕ := gapWeight (intervalGaps U)
def intervalMeans (U : List (Entry G p)) : ZMod p := gapMeans (intervalGaps U)
def nonemptyGaps (W : List (Entry G p)) : Prop := gapNonempty (allGaps W)

def addTrailingGap (L : List (Finset (ZMod p))) (V : List (Entry G p)) : List (Entry G p) :=
  match V.getLast? with
  | some (h, Lv) => V.dropLast ++ [(h, Lv ++ L)]
  | none => []

def IntEq (I₁ I₂ : List (Entry G p)) : Prop :=
  I₁.map Prod.fst = I₂.map Prod.fst ∧ I₁.dropLast.map Prod.snd = I₂.dropLast.map Prod.snd

lemma allGaps_nil : allGaps (G := G) (p := p) [] = [] := rfl

lemma allGaps_cons (e : Entry G p) (W : List (Entry G p)) :
    allGaps (e :: W) = e.2 ++ allGaps W := rfl

lemma allGaps_append (U V : List (Entry G p)) :
    allGaps (U ++ V) = allGaps U ++ allGaps V := by
  simp [allGaps]

lemma allGaps_perm_of_perm {W₁ W₂ : List (Entry G p)} (h : W₁.Perm W₂) :
    (allGaps W₁).Perm (allGaps W₂) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => simp only [allGaps_cons]; exact ih.append_left e.2
  | swap e₁ e₂ W =>
    simp only [allGaps_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma allGaps_perm_of_isRotated {W₁ W₂ : List (Entry G p)} (h : W₁ ~r W₂) :
    (allGaps W₁).Perm (allGaps W₂) :=
  allGaps_perm_of_perm h.perm

lemma totalWeight_of_isRotated {W₁ W₂ : List (Entry G p)} (h : W₁ ~r W₂) :
    totalWeight W₁ = totalWeight W₂ :=
  gapWeight_perm (allGaps_perm_of_isRotated h)

lemma allSum_of_isRotated {W₁ W₂ : List (Entry G p)} (h : W₁ ~r W₂) :
    allSum W₁ = allSum W₂ :=
  gapSum_perm (allGaps_perm_of_isRotated h)

lemma nonemptyGaps_of_isRotated {W₁ W₂ : List (Entry G p)} (h : W₁ ~r W₂) :
    nonemptyGaps W₁ ↔ nonemptyGaps W₂ := by
  have hp := allGaps_perm_of_isRotated h
  constructor <;> intro hn A hA
  · exact hn A (hp.mem_iff.mpr hA)
  · exact hn A (hp.mem_iff.mp hA)

lemma allGaps_eq_intervalGaps_append_lastGap (U : List (Entry G p)) :
    allGaps U = intervalGaps U ++ lastGap U := by
  rcases U.eq_nil_or_concat with rfl | ⟨U₀, e, rfl⟩
  · rfl
  · simp [allGaps, intervalGaps, lastGap]

lemma intervalGaps_cons_of_ne_nil (e : Entry G p) {U : List (Entry G p)} (hU : U ≠ []) :
    intervalGaps (e :: U) = e.2 ++ intervalGaps U := by
  cases U with
  | nil => exact (hU rfl).elim
  | cons e' rest => simp [intervalGaps]

lemma intervalGaps_append_singleton (U : List (Entry G p)) (e : Entry G p) :
    intervalGaps (U ++ [e]) = allGaps U := by
  simp [intervalGaps, allGaps]

lemma intervalGaps_singleton (e : Entry G p) :
    intervalGaps [e] = [] := rfl

lemma intervalGaps_sub_allGaps {I W : List (Entry G p)} (hI : I <:+: W) :
    ∀ A ∈ intervalGaps I, A ∈ allGaps W := by
  obtain ⟨l, r, rfl⟩ := hI
  intro A hA
  rw [allGaps_append, allGaps_append]
  have h1 : A ∈ allGaps I := by
    rw [allGaps_eq_intervalGaps_append_lastGap]
    exact List.mem_append_left _ hA
  exact List.mem_append_left _ (List.mem_append_right _ h1)

lemma gapNonempty_interval_of_infix {I W : List (Entry G p)} (hI : I <:+: W)
    (hW : nonemptyGaps W) : gapNonempty (intervalGaps I) :=
  fun A hA => hW A (intervalGaps_sub_allGaps hI A hA)

lemma intervalWeight_le_totalWeight_of_infix {I W : List (Entry G p)} (hI : I <:+: W) :
    intervalWeight I ≤ totalWeight W := by
  obtain ⟨l, r, rfl⟩ := hI
  simp only [totalWeight, intervalWeight, allGaps_append, gapWeight_append]
  have h1 : intervalWeight I ≤ totalWeight I := by
    simp only [totalWeight, intervalWeight, allGaps_eq_intervalGaps_append_lastGap, gapWeight_append]
    omega
  simp only [totalWeight, intervalWeight] at h1
  omega

lemma addTrailingGap_nil (L : List (Finset (ZMod p))) :
    addTrailingGap L ([] : List (Entry G p)) = [] := rfl

lemma addTrailingGap_append_singleton (L : List (Finset (ZMod p))) (V₀ : List (Entry G p))
    (h : G) (Lv : List (Finset (ZMod p))) :
    addTrailingGap L (V₀ ++ [(h, Lv)]) = V₀ ++ [(h, Lv ++ L)] := by
  simp [addTrailingGap]

lemma addTrailingGap_length (L : List (Finset (ZMod p))) (V : List (Entry G p)) :
    (addTrailingGap L V).length = V.length := by
  rcases V.eq_nil_or_concat with rfl | ⟨V₀, ⟨h, Lv⟩, rfl⟩
  · rfl
  · simp [addTrailingGap_append_singleton]

lemma addTrailingGap_ne_nil {L : List (Finset (ZMod p))} {V : List (Entry G p)} (hV : V ≠ []) :
    addTrailingGap L V ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [addTrailingGap_length] at this
  exact hV (List.eq_nil_of_length_eq_zero this)

lemma addTrailingGap_addTrailingGap (L₁ L₂ : List (Finset (ZMod p))) (V : List (Entry G p)) :
    addTrailingGap L₁ (addTrailingGap L₂ V) = addTrailingGap (L₂ ++ L₁) V := by
  rcases V.eq_nil_or_concat with rfl | ⟨V₀, ⟨h, Lv⟩, rfl⟩
  · rfl
  · simp [addTrailingGap_append_singleton, List.append_assoc]

lemma addTrailingGap_append_of_ne_nil (L : List (Finset (ZMod p))) (A : List (Entry G p))
    {B : List (Entry G p)} (hB : B ≠ []) :
    addTrailingGap L (A ++ B) = A ++ addTrailingGap L B := by
  rcases B.eq_nil_or_concat with rfl | ⟨B₀, ⟨h, Lb⟩, rfl⟩
  · exact (hB rfl).elim
  · rw [List.concat_eq_append, ← List.append_assoc, addTrailingGap_append_singleton,
      addTrailingGap_append_singleton, List.append_assoc]

lemma lastGap_addTrailingGap (L : List (Finset (ZMod p))) {V : List (Entry G p)} (hV : V ≠ []) :
    lastGap (addTrailingGap L V) = lastGap V ++ L := by
  rcases V.eq_nil_or_concat with rfl | ⟨V₀, ⟨h, Lv⟩, rfl⟩
  · exact (hV rfl).elim
  · simp [addTrailingGap_append_singleton, lastGap]

lemma allGaps_addTrailingGap (L : List (Finset (ZMod p))) {V : List (Entry G p)} (hV : V ≠ []) :
    allGaps (addTrailingGap L V) = allGaps V ++ L := by
  rcases V.eq_nil_or_concat with rfl | ⟨V₀, ⟨h, Lv⟩, rfl⟩
  · exact (hV rfl).elim
  · simp [addTrailingGap_append_singleton, allGaps_append, allGaps, List.append_assoc]

lemma intEq_refl (I : List (Entry G p)) : IntEq I I := ⟨rfl, rfl⟩

lemma intEq_symm {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) : IntEq I₂ I₁ :=
  ⟨h.1.symm, h.2.symm⟩

lemma intEq_trans {I₁ I₂ I₃ : List (Entry G p)} (h₁ : IntEq I₁ I₂) (h₂ : IntEq I₂ I₃) :
    IntEq I₁ I₃ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

lemma intEq_length {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    I₁.length = I₂.length := by
  have := congrArg List.length h.1
  simpa using this

lemma intEq_intervalGaps {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    intervalGaps I₁ = intervalGaps I₂ := by
  simp only [intervalGaps, h.2]

lemma intEq_addTrailingGap (L : List (Finset (ZMod p))) (I : List (Entry G p)) :
    IntEq I (addTrailingGap L I) := by
  rcases I.eq_nil_or_concat with rfl | ⟨I₀, ⟨h, Li⟩, rfl⟩
  · exact intEq_refl []
  · simp [IntEq, addTrailingGap_append_singleton]

lemma intEq_take {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) (k : ℕ) :
    IntEq (I₁.take k) (I₂.take k) := by
  have hlen := intEq_length h
  constructor
  · rw [List.map_take, List.map_take, h.1]
  · by_cases hk : k < I₁.length
    · have h1 : (I₁.take k).dropLast = (I₁.dropLast).take (k - 1) := by
        rcases k with _ | k
        · simp
        · simp [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ I₁.length),
            Nat.min_eq_left (by omega : k ≤ I₁.length - 1)]
      have h2 : (I₂.take k).dropLast = (I₂.dropLast).take (k - 1) := by
        rcases k with _ | k
        · simp
        · simp [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ I₂.length),
            Nat.min_eq_left (by omega : k ≤ I₂.length - 1)]
      rw [h1, h2, List.map_take, List.map_take, h.2]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      exact h.2

lemma intEq_infix_transfer {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂)
    {E₁ : List (Entry G p)} (hE₁ : E₁ <:+: I₁) :
    ∃ E₂, E₂ <:+: I₂ ∧ IntEq E₁ E₂ := by
  obtain ⟨l, r, rfl⟩ := hE₁
  let l₂ := I₂.take l.length
  let E₂ := (I₂.drop l.length).take E₁.length
  let r₂ := I₂.drop (l.length + E₁.length)
  have hlen := intEq_length h
  have hsplit : I₂ = l₂ ++ E₂ ++ r₂ := by
    simp only [l₂, E₂, r₂, List.append_assoc, List.take_append_drop]
    have : (I₂.drop l.length).drop E₁.length = I₂.drop (l.length + E₁.length) := by
      rw [List.drop_drop, add_comm]
    rw [← this, List.take_append_drop, List.take_append_drop]
  refine ⟨E₂, ⟨l₂, r₂, hsplit.symm⟩, ?_, ?_⟩
  · have h1 : (I₂.map Prod.fst) = (l.map Prod.fst) ++ (E₁.map Prod.fst) ++ (r.map Prod.fst) := by
      rw [← h.1, List.map_append, List.map_append]
    have hE₂ : E₂.map Prod.fst = ((I₂.map Prod.fst).drop l.length).take E₁.length := by
      simp [E₂, List.map_take, List.map_drop]
    rw [hE₂, h1, List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  · by_cases hE_nil : E₁ = []
    · subst hE_nil; simp [E₂]
    · have hE_pos : 1 ≤ E₁.length := List.length_pos_iff.mpr hE_nil
      have hsub : l.length + E₁.length - 1 ≤ (l ++ E₁ ++ r).length - 1 := by
        simp; omega
      have hd1 : (l ++ E₁ ++ r).dropLast.map Prod.snd =
          (l.map Prod.snd) ++ (E₁.dropLast.map Prod.snd) ++
          (if r = [] then [] else [lastGap E₁] ++ r.dropLast.map Prod.snd) := by
        rcases E₁.eq_nil_or_concat with rfl | ⟨E₀, e, rfl⟩
        · exact (hE_nil rfl).elim
        · rw [List.concat_eq_append]
          rcases r.eq_nil_or_concat with rfl | ⟨r₀, er, rfl⟩
          · simp [List.append_assoc]
          · rw [List.concat_eq_append]
            have hrne : r₀ ++ [er] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            rw [List.dropLast_append_of_ne_nil hrne]
            simp [lastGap, List.append_assoc, hrne]
      have hdrop2 : E₂.dropLast = (I₂.dropLast.drop l.length).take (E₁.length - 1) := by
        simp only [E₂, List.dropLast_eq_take, List.length_take, List.length_drop]
        have hmin : min E₁.length (I₂.length - l.length) = E₁.length := by
          simp at hlen; omega
        rw [hmin, List.take_take, Nat.min_eq_left (by omega : E₁.length - 1 ≤ E₁.length),
          List.drop_take, List.take_take]
        congr 1
        simp at hlen
        omega
      rw [hdrop2, List.map_take, List.map_drop, ← h.2, hd1, List.append_assoc,
        List.drop_left' (by simp), List.take_left' (by simp)]

lemma exists_infix_intEq_addTrailingGap (L : List (Finset (ZMod p))) {V I : List (Entry G p)}
    (hI : I <:+: V) :
    ∃ I', I' <:+: addTrailingGap L V ∧ IntEq I I' :=
  intEq_infix_transfer (intEq_addTrailingGap L V) hI

lemma exists_infix_intEq_of_addTrailingGap (L : List (Finset (ZMod p))) {V I' : List (Entry G p)}
    (hI' : I' <:+: addTrailingGap L V) :
    ∃ I, I <:+: V ∧ IntEq I' I :=
  intEq_infix_transfer (intEq_symm (intEq_addTrailingGap L V)) hI'

/-- Products of `k` ordinary letters and all gap sets in `U` (including the last gap). -/
def fullProd (φ : ZMod p → G) : ℕ → List (Entry G p) → Set G
  | k, [] => if k = 0 then {1} else ∅
  | k, (g, L) :: rest =>
      { x | ∃ s ∈ gapSum L,
            (∃ y ∈ fullProd φ k rest, x = φ s * y) ∨
            (∃ k', k = k' + 1 ∧ ∃ y ∈ fullProd φ k' rest, x = g * φ s * y) }

/-- Products of `k` ordinary letters and internal gap sets in `U` (excluding the last gap). -/
def intProd (φ : ZMod p → G) : ℕ → List (Entry G p) → Set G
  | k, [] => if k = 0 then {1} else ∅
  | k, [(g, _)] => (if k = 0 then {1} else ∅) ∪ (if k = 1 then {g} else ∅)
  | k, (g, L) :: e :: rest =>
      { x | ∃ s ∈ gapSum L,
            (∃ y ∈ intProd φ k (e :: rest), x = φ s * y) ∨
            (∃ k', k = k' + 1 ∧ ∃ y ∈ intProd φ k' (e :: rest), x = g * φ s * y) }

lemma fullProd_append (φ : ZMod p → G) {U V : List (Entry G p)} {k₁ k₂ : ℕ} {x y : G}
    (hx : x ∈ fullProd φ k₁ U) (hy : y ∈ fullProd φ k₂ V) :
    x * y ∈ fullProd φ (k₁ + k₂) (U ++ V) := by
  induction U generalizing k₁ x with
  | nil =>
    simp only [fullProd] at hx
    split_ifs at hx with h0
    · subst h0; simp only [Set.mem_singleton_iff] at hx; subst hx; simpa using hy
    · exact hx.elim
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    obtain ⟨s, hs, ⟨u, hu, rfl⟩ | ⟨k', rfl, u, hu, rfl⟩⟩ := hx
    · refine ⟨s, hs, Or.inl ⟨u * y, ih hu, by rw [mul_assoc]⟩⟩
    · refine ⟨s, hs, Or.inr ⟨k' + k₂, by omega, u * y, ih hu, by simp [mul_assoc]⟩⟩

lemma fullProd_append_iff (φ : ZMod p → G) (U V : List (Entry G p)) (k : ℕ) (z : G) :
    z ∈ fullProd φ k (U ++ V) ↔
      ∃ k₁ k₂ x y, k = k₁ + k₂ ∧ x ∈ fullProd φ k₁ U ∧ y ∈ fullProd φ k₂ V ∧ z = x * y := by
  constructor
  · induction U generalizing k z with
    | nil =>
      intro hz
      exact ⟨0, k, 1, z, by omega, by simp [fullProd], hz, (one_mul z).symm⟩
    | cons e rest ih =>
      intro hz
      rcases e with ⟨g, L⟩
      obtain ⟨s, hs, ⟨u, hu, rfl⟩ | ⟨k', rfl, u, hu, rfl⟩⟩ := hz
      · obtain ⟨k₁, k₂, x, y, rfl, hx, hy, rfl⟩ := ih k u hu
        exact ⟨k₁, k₂, φ s * x, y, rfl, ⟨s, hs, Or.inl ⟨x, hx, rfl⟩⟩, hy, (mul_assoc _ _ _).symm⟩
      · obtain ⟨k₁, k₂, x, y, rfl, hx, hy, rfl⟩ := ih k' u hu
        exact ⟨k₁ + 1, k₂, g * φ s * x, y, by omega,
          ⟨s, hs, Or.inr ⟨k₁, rfl, x, hx, rfl⟩⟩, hy, (mul_assoc _ _ _).symm⟩
  · rintro ⟨k₁, k₂, x, y, rfl, hx, hy, rfl⟩
    exact fullProd_append φ hx hy

lemma fullProd_eq_intProd_mul_last (φ : ZMod p → G) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (k : ℕ) {U : List (Entry G p)} (hU : U ≠ []) (x : G) :
    x ∈ fullProd φ k U ↔ ∃ y ∈ intProd φ k U, ∃ s ∈ gapSum (lastGap U), x = y * φ s := by
  induction U generalizing k x with
  | nil => exact (hU rfl).elim
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    cases rest with
    | nil =>
      simp only [fullProd, intProd, lastGap, List.getLast?_singleton, Set.mem_setOf_eq,
        Set.mem_union]
      constructor
      · rintro ⟨s, hs, ⟨y, hy, rfl⟩ | ⟨k', rfl, y, hy, rfl⟩⟩
        · split_ifs at hy with hk0
          · subst hk0; simp only [Set.mem_singleton_iff] at hy; subst hy
            exact ⟨1, Or.inl (by simp), s, hs, by simp⟩
          · exact hy.elim
        · split_ifs at hy with hk0
          · subst hk0; simp only [Set.mem_singleton_iff] at hy; subst hy
            exact ⟨g, Or.inr (by simp), s, hs, by simp⟩
          · exact hy.elim
      · rintro ⟨y, hy0 | hy1, s, hs, rfl⟩
        · split_ifs at hy0 with hk0
          · subst hk0; simp only [Set.mem_singleton_iff] at hy0; subst hy0
            exact ⟨s, hs, Or.inl ⟨1, by simp, by simp⟩⟩
          · exact hy0.elim
        · split_ifs at hy1 with hk1
          · subst hk1; simp only [Set.mem_singleton_iff] at hy1; subst hy1
            exact ⟨s, hs, Or.inr ⟨0, rfl, 1, by simp, by simp⟩⟩
          · exact hy1.elim
    | cons e' rest' =>
      have hne : e' :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlast : lastGap ((g, L) :: e' :: rest') = lastGap (e' :: rest') := by
        simp [lastGap]
      rw [hlast]
      constructor
      · rintro ⟨s, hs, ⟨y, hy, rfl⟩ | ⟨k', rfl, y, hy, rfl⟩⟩
        · obtain ⟨u, hu, t, ht, rfl⟩ := (ih k hne y).mp hy
          exact ⟨φ s * u, ⟨s, hs, Or.inl ⟨u, hu, rfl⟩⟩, t, ht, (mul_assoc _ _ _).symm⟩
        · obtain ⟨u, hu, t, ht, rfl⟩ := (ih k' hne y).mp hy
          exact ⟨g * φ s * u, ⟨s, hs, Or.inr ⟨k', rfl, u, hu, rfl⟩⟩, t, ht, (mul_assoc _ _ _).symm⟩
      · rintro ⟨y, ⟨s, hs, ⟨u, hu, rfl⟩ | ⟨k', rfl, u, hu, rfl⟩⟩, t, ht, rfl⟩
        · exact ⟨s, hs, Or.inl ⟨u * φ t, (ih k hne _).mpr ⟨u, hu, t, ht, rfl⟩, mul_assoc _ _ _⟩⟩
        · exact ⟨s, hs, Or.inr ⟨k', rfl, u * φ t, (ih k' hne _).mpr ⟨u, hu, t, ht, rfl⟩,
            mul_assoc _ _ _⟩⟩

lemma intProd_append_of_ne_nil (φ : ZMod p → G) {U V : List (Entry G p)} (hV : V ≠ [])
    {k₁ k₂ : ℕ} {x y : G} (hx : x ∈ fullProd φ k₁ U) (hy : y ∈ intProd φ k₂ V) :
    x * y ∈ intProd φ (k₁ + k₂) (U ++ V) := by
  induction U generalizing k₁ x with
  | nil =>
    simp only [fullProd] at hx
    split_ifs at hx with h0
    · subst h0; simp only [Set.mem_singleton_iff] at hx; subst hx; simpa using hy
    · exact hx.elim
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    have hne : rest ++ V ≠ [] := fun h => hV (List.append_eq_nil_iff.mp h).2
    rcases List.exists_cons_of_ne_nil hne with ⟨e', r', heq⟩
    obtain ⟨s, hs, ⟨u, hu, rfl⟩ | ⟨k', rfl, u, hu, rfl⟩⟩ := hx
    · have hrec := ih hu
      rw [List.cons_append, heq]
      rw [heq] at hrec
      exact ⟨s, hs, Or.inl ⟨u * y, hrec, by rw [mul_assoc]⟩⟩
    · have hrec := ih hu
      rw [List.cons_append, heq]
      rw [heq] at hrec
      exact ⟨s, hs, Or.inr ⟨k' + k₂, by omega, u * y, hrec, by simp [mul_assoc]⟩⟩

lemma intProd_eq_of_intEq (φ : ZMod p → G) {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) (k : ℕ) :
    intProd φ k I₁ = intProd φ k I₂ := by
  induction I₁ generalizing I₂ k with
  | nil =>
    have h2 : I₂ = [] := List.eq_nil_of_length_eq_zero (intEq_length h).symm
    subst h2; rfl
  | cons e₁ rest₁ ih =>
    cases I₂ with
    | nil => exact absurd (intEq_length h) (by simp)
    | cons e₂ rest₂ =>
      rcases e₁ with ⟨g₁, L₁⟩
      rcases e₂ with ⟨g₂, L₂⟩
      have hg : g₁ = g₂ := by
        have := h.1; simp only [List.map_cons, List.cons.injEq] at this; exact this.1
      subst hg
      cases rest₁ with
      | nil =>
        have hr2 : rest₂ = [] := by have := intEq_length h; simpa using this.symm
        subst hr2; rfl
      | cons e₁' r₁ =>
        cases rest₂ with
        | nil => exact absurd (intEq_length h) (by simp)
        | cons e₂' r₂ =>
          have hL : L₁ = L₂ := by
            have := h.2; simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.map_cons, List.cons.injEq] at this
            exact this.1
          subst hL
          have hrest : IntEq (e₁' :: r₁) (e₂' :: r₂) := by
            constructor
            · exact (List.cons.inj h.1).2
            · have := h.2
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
                List.map_cons] at this
              exact (List.cons.inj this).2
          ext x
          simp only [intProd, Set.mem_setOf_eq, ih hrest]

lemma fullProd_zero_of_mem_allSum (φ : ZMod p → G) (hφ0 : φ 0 = 1)
    (hφ_add : ∀ a b, φ (a + b) = φ a * φ b) (V : List (Entry G p)) {x : ZMod p}
    (hx : x ∈ allSum V) : φ x ∈ fullProd φ 0 V := by
  induction V generalizing x with
  | nil =>
    simp only [allSum, allGaps_nil, gapSum_nil, mem_singleton] at hx
    subst hx; simp [fullProd, hφ0]
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    simp only [allSum, allGaps_cons, gapSum_append] at hx
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.mp hx
    exact ⟨s, hs, Or.inl ⟨φ t, ih ht, hφ_add s t⟩⟩

noncomputable def retSet (φ : ZMod p → G) (m : ℕ) (U : List (Entry G p)) : Finset (ZMod p) :=
  letI := Classical.decPred (fun a : ZMod p => φ a ∈ intProd φ m U)
  univ.filter fun a : ZMod p => φ a ∈ intProd φ m U

lemma mem_retSet (φ : ZMod p → G) (m : ℕ) (U : List (Entry G p)) (a : ZMod p) :
    a ∈ retSet φ m U ↔ φ a ∈ intProd φ m U := by
  simp [retSet]

lemma retSet_eq_of_intEq (φ : ZMod p → G) (m : ℕ) {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    retSet φ m I₁ = retSet φ m I₂ := by
  ext a; simp only [mem_retSet, intProd_eq_of_intEq φ h]

noncomputable def circleTargets (φ : ZMod p → G) (q m : ℕ) (W : List (Entry G p)) : Finset (ZMod p) :=
  letI := Classical.decPred (fun a : ZMod p => ∃ W', W ~r W' ∧ φ a ∈ fullProd φ (q * m) W')
  univ.filter fun a : ZMod p => ∃ W', W ~r W' ∧ φ a ∈ fullProd φ (q * m) W'

lemma mem_circleTargets (φ : ZMod p → G) (q m : ℕ) (W : List (Entry G p)) (a : ZMod p) :
    a ∈ circleTargets φ q m W ↔ ∃ W', W ~r W' ∧ φ a ∈ fullProd φ (q * m) W' := by
  simp [circleTargets]

lemma circleTargets_of_isRotated (φ : ZMod p → G) (q m : ℕ) {W₁ W₂ : List (Entry G p)}
    (h : W₁ ~r W₂) : circleTargets φ q m W₁ = circleTargets φ q m W₂ := by
  ext a
  simp only [mem_circleTargets]
  exact ⟨fun ⟨W', hr, hm⟩ => ⟨W', h.symm.trans hr, hm⟩, fun ⟨W', hr, hm⟩ => ⟨W', h.trans hr, hm⟩⟩

noncomputable def removeArc (φ : ZMod p → G) (m : ℕ) (U V : List (Entry G p)) : List (Entry G p) :=
  addTrailingGap ([retSet φ m U] ++ lastGap U) V

def Admissible (φ : ZMod p → G) (q m s : ℕ) (W : List (Entry G p)) : Prop :=
  W.length = q * (s + 1) - 1 ∧ nonemptyGaps W ∧ 0 ∉ circleTargets φ q m W ∧ p - q ≤ totalWeight W

def rigid (φ : ZMod p → G) (m : ℕ) (U : List (Entry G p)) : Prop :=
  wt (retSet φ m U) = intervalWeight U

def Flexible (φ : ZMod p → G) (m s : ℕ) (U : List (Entry G p)) : Prop :=
  U.length = s + 1 ∧ ¬ rigid φ m U

noncomputable def val (φ : ZMod p → G) (m : ℕ) (U : List (Entry G p)) : ZMod p :=
  mean (retSet φ m U) - intervalMeans U

def good (φ : ZMod p → G) (m : ℕ) (c : ZMod p) (I : List (Entry G p)) : Prop :=
  ∀ x ∈ intervalSum I, c + x ∈ retSet φ m I

lemma admissible_of_isRotated {φ : ZMod p → G} {q m s : ℕ} {W₁ W₂ : List (Entry G p)}
    (hr : W₁ ~r W₂) (hW : Admissible φ q m s W₁) : Admissible φ q m s W₂ :=
  ⟨by rw [← hr.perm.length_eq]; exact hW.1, (nonemptyGaps_of_isRotated hr).mp hW.2.1,
   by rw [← circleTargets_of_isRotated φ q m hr]; exact hW.2.2.1,
   by rw [← totalWeight_of_isRotated hr]; exact hW.2.2.2⟩

lemma rigid_iff_of_intEq (φ : ZMod p → G) (m : ℕ) {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    rigid φ m I₁ ↔ rigid φ m I₂ := by
  simp only [rigid, retSet_eq_of_intEq φ m h, intervalWeight, intEq_intervalGaps h]

lemma flexible_iff_of_intEq (φ : ZMod p → G) (m s : ℕ) {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    Flexible φ m s I₁ ↔ Flexible φ m s I₂ := by
  simp only [Flexible, intEq_length h, rigid_iff_of_intEq φ m h]

lemma val_eq_of_intEq (φ : ZMod p → G) (m : ℕ) {I₁ I₂ : List (Entry G p)} (h : IntEq I₁ I₂) :
    val φ m I₁ = val φ m I₂ := by
  simp only [val, retSet_eq_of_intEq φ m h, intervalMeans, intEq_intervalGaps h]

lemma good_iff_of_intEq (φ : ZMod p → G) (m : ℕ) (c : ZMod p) {I₁ I₂ : List (Entry G p)}
    (h : IntEq I₁ I₂) : good φ m c I₁ ↔ good φ m c I₂ := by
  simp only [good, intervalSum, intEq_intervalGaps h, retSet_eq_of_intEq φ m h]

lemma fullProd_exists_translate {φ : ZMod p → G} {χ : G → ZMod p}
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (U : List (Entry G p)) {t : List G} (ht : List.Sublist t (U.map Prod.fst)) :
    ∃ S : Finset (ZMod p), HasWeightedSum (allGaps U) S ∧
      ∀ a ∈ S, φ a * t.prod ∈ fullProd φ t.length U := by
  induction U generalizing t with
  | nil =>
    have ht0 : t = [] := List.sublist_nil.mp ht
    subst ht0
    exact ⟨{0}, .nil, fun a ha => by
      rw [mem_singleton.mp ha]; simp [fullProd, hφ0]⟩
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    simp only [List.map_cons] at ht
    rcases List.sublist_cons_iff.mp ht with ht' | ⟨t', rfl, ht'⟩
    · obtain ⟨S', hws', hmem'⟩ := ih ht'
      refine ⟨scaleSet 1 (gapSum L) + S',
        (HasWeightedSum.of_gapSum one_ne_zero L).append hws', ?_⟩
      intro a ha
      obtain ⟨_, hu, b, hb, rfl⟩ := mem_add.mp ha
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      refine ⟨s, hs, Or.inl ⟨φ b * t.prod, hmem' b hb, ?_⟩⟩
      rw [one_mul, hφ_add, mul_assoc]
    · obtain ⟨S', hws', hmem'⟩ := ih ht'
      refine ⟨scaleSet (χ g) (gapSum L) + scaleSet (χ g) S',
        (HasWeightedSum.of_gapSum (hχ_ne g) L).append (hws'.scale (hχ_ne g)), ?_⟩
      intro a ha
      obtain ⟨_, hu, _, hv, rfl⟩ := mem_add.mp ha
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      refine ⟨s, hs, Or.inr ⟨t'.length, rfl, φ b * t'.prod, hmem' b hb, ?_⟩⟩
      rw [hφ_add, List.prod_cons, ← mul_assoc, ← mul_assoc]
      congr 1
      calc φ (χ g * s) * φ (χ g * b) * g
          = φ (χ g * s) * (φ (χ g * b) * g) := by rw [mul_assoc]
        _ = φ (χ g * s) * (g * φ b) := by rw [← hχ_conj]
        _ = (φ (χ g * s) * g) * φ b := by rw [← mul_assoc]
        _ = (g * φ s) * φ b := by rw [← hχ_conj]

lemma intProd_exists_translate {φ : ZMod p → G} {χ : G → ZMod p}
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (U : List (Entry G p)) {t : List G} (ht : List.Sublist t (U.map Prod.fst)) :
    ∃ S : Finset (ZMod p), HasWeightedSum (intervalGaps U) S ∧
      ∀ a ∈ S, φ a * t.prod ∈ intProd φ t.length U := by
  induction U generalizing t with
  | nil =>
    have ht0 : t = [] := List.sublist_nil.mp ht
    subst ht0
    exact ⟨{0}, .nil, fun a ha => by rw [mem_singleton.mp ha]; simp [intProd, hφ0]⟩
  | cons e rest ih =>
    rcases e with ⟨g, L⟩
    cases rest with
    | nil =>
      simp only [List.map_singleton] at ht
      rcases List.sublist_cons_iff.mp ht with ht' | ⟨t', rfl, ht'⟩
      · have h0 : t = [] := List.sublist_nil.mp ht'
        subst h0
        exact ⟨{0}, .nil, fun a ha => by
          rw [mem_singleton.mp ha]; simp [intProd, hφ0]⟩
      · have h0 : t' = [] := List.sublist_nil.mp ht'
        subst h0
        exact ⟨{0}, .nil, fun a ha => by
          rw [mem_singleton.mp ha]; simp [intProd, hφ0]⟩
    | cons e' rest' =>
      simp only [List.map_cons] at ht
      rw [intervalGaps_cons_of_ne_nil _ (List.cons_ne_nil _ _)]
      rcases List.sublist_cons_iff.mp ht with ht' | ⟨t', rfl, ht'⟩
      · obtain ⟨S', hws', hmem'⟩ := ih ht'
        refine ⟨scaleSet 1 (gapSum L) + S',
          (HasWeightedSum.of_gapSum one_ne_zero L).append hws', ?_⟩
        intro a ha
        obtain ⟨_, hu, b, hb, rfl⟩ := mem_add.mp ha
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
        refine ⟨s, hs, Or.inl ⟨φ b * t.prod, hmem' b hb, ?_⟩⟩
        rw [one_mul, hφ_add, mul_assoc]
      · obtain ⟨S', hws', hmem'⟩ := ih ht'
        refine ⟨scaleSet (χ g) (gapSum L) + scaleSet (χ g) S',
          (HasWeightedSum.of_gapSum (hχ_ne g) L).append (hws'.scale (hχ_ne g)), ?_⟩
        intro a ha
        obtain ⟨_, hu, _, hv, rfl⟩ := mem_add.mp ha
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
        refine ⟨s, hs, Or.inr ⟨t'.length, rfl, φ b * t'.prod, hmem' b hb, ?_⟩⟩
        rw [hφ_add, List.prod_cons, ← mul_assoc, ← mul_assoc]
        congr 1
        calc φ (χ g * s) * φ (χ g * b) * g
            = φ (χ g * s) * (φ (χ g * b) * g) := by rw [mul_assoc]
          _ = φ (χ g * s) * (g * φ b) := by rw [← hχ_conj]
          _ = (φ (χ g * s) * g) * φ b := by rw [← mul_assoc]
          _ = (g * φ s) * φ b := by rw [← hχ_conj]

lemma retSet_nonempty_and_wt_ge {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    {U : List (Entry G p)} (hUlen : s ≤ U.length) (hUne : gapNonempty (intervalGaps U)) :
    (retSet φ m U).Nonempty ∧ min (p - 1) (intervalWeight U) ≤ wt (retSet φ m U) := by
  have htake : ((U.map Prod.fst).take s).length = s := by simp [hUlen]
  obtain ⟨t, ht_take, ht_len, ht_mem⟩ := hwin _ htake
  have ht : List.Sublist t (U.map Prod.fst) := ht_take.trans (List.take_sublist _ _)
  obtain ⟨a₀, ha₀⟩ := hφ_surj t.prod ht_mem
  obtain ⟨S, hws, hmem⟩ := intProd_exists_translate hφ0 hφ_add hχ_ne hχ_conj U ht
  have hsub : S.image (· + a₀) ⊆ retSet φ m U := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    rw [mem_retSet, hφ_add, ha₀, ← ht_len]
    exact hmem a ha
  have hSne : S.Nonempty := hws.nonempty hUne
  have hne : (retSet φ m U).Nonempty := (hSne.image _).mono hsub
  have hwt_le : wt S ≤ wt (retSet φ m U) := by
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (add_left_injective a₀)] at h1
    unfold wt; omega
  exact ⟨hne, (hws.wt_ge hUne).trans hwt_le⟩

lemma exists_multi_return {m s : ℕ}
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K) :
    ∀ (q : ℕ) (w : List G), q * s ≤ w.length →
      ∃ t, List.Sublist t w ∧ t.length = q * m ∧ t.prod ∈ K := by
  intro q
  induction q with
  | zero => intro w _; exact ⟨[], List.nil_sublist _, by simp, K.one_mem⟩
  | succ q ih =>
    intro w hlen
    have hs : s ≤ w.length := by rw [Nat.succ_mul] at hlen; omega
    obtain ⟨t₁, ht₁, hl₁, hm₁⟩ := hwin (w.take s) (by simp [hs])
    obtain ⟨t₂, ht₂, hl₂, hm₂⟩ := ih (w.drop s) (by
      rw [List.length_drop]; rw [Nat.succ_mul] at hlen; omega)
    refine ⟨t₁ ++ t₂, ?_, by rw [List.length_append, hl₁, hl₂, Nat.succ_mul, add_comm],
      by rw [List.prod_append]; exact K.mul_mem hm₁ hm₂⟩
    have h1 := ht₁.append ht₂
    rwa [List.take_append_drop] at h1

lemma totalWeight_le_of_admissible {φ : ZMod p → G} {χ : G → ZMod p} {q m s : ℕ}
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    {W : List (Entry G p)} (hW : Admissible φ q m s W) :
    totalWeight W ≤ p - 2 ∧ 2 ≤ q := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hW0 : W = [] := by have := hW.1; simpa using this
    subst hW0
    have h0mem : (0 : ZMod p) ∈ circleTargets φ 0 m [] := by
      rw [mem_circleTargets]
      exact ⟨[], .refl _, by simp [fullProd, hφ0]⟩
    exact hW.2.2.1 h0mem
  have hqs : q * s ≤ (W.map Prod.fst).length := by
    rw [List.length_map, hW.1]
    have : q * (s + 1) = q * s + q := by ring
    omega
  obtain ⟨t, ht, ht_len, ht_mem⟩ := exists_multi_return hwin q (W.map Prod.fst) hqs
  obtain ⟨a₀, ha₀⟩ := hφ_surj t.prod ht_mem
  obtain ⟨S, hws, hmem⟩ := fullProd_exists_translate hφ0 hφ_add hχ_ne hχ_conj W ht
  have hsub : S.image (· + a₀) ⊆ circleTargets φ q m W := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    rw [mem_circleTargets]
    refine ⟨W, .refl _, ?_⟩
    rw [hφ_add, ha₀, ← ht_len]
    exact hmem a ha
  have hTlt : (circleTargets φ q m W).card < p := by
    have hss : circleTargets φ q m W ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => hW.2.2.1 (heq ▸ mem_univ 0)⟩
    simpa [ZMod.card] using card_lt_card hss
  have hSlt : S.card < p := by
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (add_left_injective a₀)] at h1
    omega
  have hwtS : wt S ≤ p - 2 := by unfold wt; omega
  have hge := hws.wt_ge hW.2.1
  have htw : totalWeight W ≤ p - 2 := by
    unfold totalWeight
    omega
  exact ⟨htw, by have := hW.2.2.2; omega⟩

lemma retSet_add_left_subset {φ : ZMod p → G} (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (m : ℕ) (g : G) (L : List (Finset (ZMod p))) {J : List (Entry G p)} (hJ : J ≠ []) :
    gapSum L + retSet φ m J ⊆ retSet φ m ((g, L) :: J) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  rw [mem_retSet] at hb ⊢
  rcases List.exists_cons_of_ne_nil hJ with ⟨e, rest, rfl⟩
  exact ⟨a, ha, Or.inl ⟨φ b, hb, hφ_add a b⟩⟩

lemma retSet_add_right_subset {φ : ZMod p → G} (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (m : ℕ) {I : List (Entry G p)} (hI : I ≠ []) (e : Entry G p) :
    retSet φ m I + gapSum (lastGap I) ⊆ retSet φ m (I ++ [e]) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
  rw [mem_retSet] at ha ⊢
  have hfull : φ a * φ b ∈ fullProd φ m I :=
    (fullProd_eq_intProd_mul_last φ hφ_add m hI _).mpr ⟨φ a, ha, b, hb, rfl⟩
  have h1 : (1 : G) ∈ intProd φ 0 [e] := by rcases e with ⟨g, L⟩; simp [intProd]
  have hprod := intProd_append_of_ne_nil φ (List.cons_ne_nil e []) hfull h1
  rw [mul_one, add_zero, ← hφ_add] at hprod
  exact hprod

lemma prime_slide {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {U : List (Entry G p)} (hUlen : U.length = s + 1)
    (hUne : gapNonempty (intervalGaps U)) (hUwt : intervalWeight U ≤ p - 2)
    (hrig : rigid φ m U) :
    let I := U.take s
    let J := U.tail
    let L := gapSum (U.head (by intro h; simp [h] at hUlen)).2
    let R := gapSum (lastGap I)
    retSet φ m I + R = retSet φ m U ∧
    L + retSet φ m J = retSet φ m U ∧
    wt (retSet φ m I) = intervalWeight I ∧
    wt (retSet φ m J) = intervalWeight J ∧
    wt R = gapWeight (lastGap I) ∧
    wt L = gapWeight (U.head (by intro h; simp [h] at hUlen)).2 ∧
    val φ m U = val φ m I ∧
    val φ m U = val φ m J := by
  intro I J L R
  have hUne_nil : U ≠ [] := by intro h; simp [h] at hUlen
  rcases List.exists_cons_of_ne_nil hUne_nil with ⟨⟨g₀, L₀⟩, J₀, hUcons⟩
  have hJeq : J = J₀ := by simp [J, hUcons]
  have hJlen : J.length = s := by simp [J, hUlen]
  have hJne : J ≠ [] := by intro h; rw [h] at hJlen; simp at hJlen; omega
  have hhead : (U.head hUne_nil).2 = L₀ := by simp [hUcons]
  have hLeq : L = gapSum L₀ := by simp [L, hhead]
  have hIlen : I.length = s := by simp [I, hUlen]
  have hIne : I ≠ [] := by intro h; rw [h] at hIlen; simp at hIlen; omega
  rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUconcat⟩
  · exact (hUne_nil h0).elim
  rw [List.concat_eq_append] at hUconcat
  have hIeq : I = I₀ := by
    have hI₀len : I₀.length = s := by
      have := congrArg List.length hUconcat; simp at this; omega
    simp [I, hUconcat, List.take_left' hI₀len]
  have hgaps_R : intervalGaps U = intervalGaps I ++ lastGap I := by
    rw [hUconcat, intervalGaps_append_singleton, ← hIeq, allGaps_eq_intervalGaps_append_lastGap]
  have hgaps_L : intervalGaps U = L₀ ++ intervalGaps J := by
    rw [hUcons, intervalGaps_cons_of_ne_nil _ (hJeq ▸ hJne), hJeq]
  have hne_I : gapNonempty (intervalGaps I) :=
    (gapNonempty_append.mp (hgaps_R ▸ hUne)).1
  have hne_R : gapNonempty (lastGap I) :=
    (gapNonempty_append.mp (hgaps_R ▸ hUne)).2
  have hne_L : gapNonempty L₀ :=
    (gapNonempty_append.mp (hgaps_L ▸ hUne)).1
  have hne_J : gapNonempty (intervalGaps J) :=
    (gapNonempty_append.mp (hgaps_L ▸ hUne)).2
  have hwt_R_eq : intervalWeight U = intervalWeight I + gapWeight (lastGap I) := by
    simp only [intervalWeight, hgaps_R, gapWeight_append]
  have hwt_L_eq : intervalWeight U = gapWeight L₀ + intervalWeight J := by
    simp only [intervalWeight, hgaps_L, gapWeight_append]
  have hsubR : retSet φ m I + R ⊆ retSet φ m U := by
    rw [hUconcat, ← hIeq]; exact retSet_add_right_subset hφ_add m hIne e_last
  have hsubL : L + retSet φ m J ⊆ retSet φ m U := by
    rw [hLeq, hUcons, ← hJeq]; exact retSet_add_left_subset hφ_add m g₀ L₀ hJne
  obtain ⟨hBIne, hBIwt⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
    (by omega : s ≤ I.length) hne_I
  obtain ⟨hBJne, hBJwt⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
    (by omega : s ≤ J.length) hne_J
  have hRne : R.Nonempty := gapSum_nonempty hne_R
  have hLne : L.Nonempty := hLeq ▸ gapSum_nonempty hne_L
  have hRwt_ge : min (p - 1) (gapWeight (lastGap I)) ≤ wt R := wt_gapSum_ge hne_R
  have hLwt_ge : min (p - 1) (gapWeight L₀) ≤ wt L := hLeq ▸ wt_gapSum_ge hne_L
  have hBUwt : wt (retSet φ m U) = intervalWeight U := hrig
  have hBU_pos : 1 ≤ (retSet φ m U).card :=
    card_pos.mpr ((hBIne.add hRne).mono hsubR)
  have hBU_lt : (retSet φ m U).card < p := by unfold wt at hBUwt; omega
  have haddR_ge := wt_add_ge hBIne hRne
  have haddR_le : wt (retSet φ m I + R) ≤ wt (retSet φ m U) := by
    have := card_le_card hsubR; unfold wt; omega
  have hBI_eq : wt (retSet φ m I) = intervalWeight I := by omega
  have hR_eq : wt R = gapWeight (lastGap I) := by omega
  have hEqR : retSet φ m I + R = retSet φ m U := by
    apply eq_of_subset_of_card_le hsubR
    have h1 := card_pos.mpr (hBIne.add hRne)
    have h2 : wt (retSet φ m U) ≤ wt (retSet φ m I + R) := by omega
    unfold wt at h2; omega
  have haddL_ge := wt_add_ge hLne hBJne
  have haddL_le : wt (L + retSet φ m J) ≤ wt (retSet φ m U) := by
    have := card_le_card hsubL; unfold wt; omega
  have hBJ_eq : wt (retSet φ m J) = intervalWeight J := by omega
  have hL_eq : wt L = gapWeight L₀ := by omega
  have hEqL : L + retSet φ m J = retSet φ m U := by
    apply eq_of_subset_of_card_le hsubL
    have h1 := card_pos.mpr (hLne.add hBJne)
    have h2 : wt (retSet φ m U) ≤ wt (L + retSet φ m J) := by omega
    unfold wt at h2; omega
  have hR_lt : R.card < p := by
    have := card_pos.mpr hRne; unfold wt at hR_eq; omega
  have hL_lt : L.card < p := by
    have := card_pos.mpr hLne; unfold wt at hL_eq; omega
  have hmeanR : mean R = gapMeans (lastGap I) :=
    mean_gapSum_of_minimal hp_odd hne_R hR_lt hR_eq
  have hmeanL : mean L = gapMeans L₀ :=
    hLeq ▸ mean_gapSum_of_minimal hp_odd hne_L (hLeq ▸ hL_lt) (hLeq ▸ hL_eq)
  have hvalI : val φ m U = val φ m I := by
    unfold val intervalMeans
    rw [hgaps_R, gapMeans_append, ← hEqR]
    have hcard_eq : (retSet φ m I + R).card = (retSet φ m I).card + R.card - 1 := by
      have h1 := card_pos.mpr hBIne
      have h2 := card_pos.mpr hRne
      have h3 := card_pos.mpr (hBIne.add hRne)
      rw [hEqR]
      unfold wt at hBUwt hBI_eq hR_eq; omega
    rw [mean_add_of_minimal hp_odd hBIne hRne (hEqR ▸ hBU_lt) hcard_eq, hmeanR]
    ring
  have hvalJ : val φ m U = val φ m J := by
    unfold val intervalMeans
    rw [hgaps_L, gapMeans_append, ← hEqL]
    have hcard_eq : (L + retSet φ m J).card = L.card + (retSet φ m J).card - 1 := by
      have h1 := card_pos.mpr hLne
      have h2 := card_pos.mpr hBJne
      have h3 := card_pos.mpr (hLne.add hBJne)
      rw [hEqL]
      unfold wt at hBUwt hBJ_eq hL_eq; omega
    rw [mean_add_of_minimal hp_odd hLne hBJne (hEqL ▸ hBU_lt) hcard_eq, hmeanL]
    ring
  exact ⟨hEqR, hEqL, hBI_eq, hBJ_eq, hR_eq, hhead ▸ hL_eq, hvalI, hvalJ⟩

lemma circleTargets_removeArc_subset {φ : ZMod p → G} (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    {q m : ℕ} (hq : 1 ≤ q) {W U V : List (Entry G p)} (hrot : W ~r U ++ V)
    (hU : U ≠ []) (hV : V ≠ []) :
    circleTargets φ (q - 1) m (removeArc φ m U V) ⊆ circleTargets φ q m W := by
  intro a ha
  rw [mem_circleTargets] at ha ⊢
  obtain ⟨W'₁, hrot', hmem'⟩ := ha
  rcases V.eq_nil_or_concat with rfl | ⟨V₀, ⟨h, Lv⟩, rfl⟩
  · exact (hV rfl).elim
  rcases U.eq_nil_or_concat with rfl | ⟨U₀, ⟨g, Lu⟩, rfl⟩
  · exact (hU rfl).elim
  simp only [List.concat_eq_append] at hrot hrot' ⊢
  have hrem : removeArc φ m (U₀ ++ [(g, Lu)]) (V₀ ++ [(h, Lv)]) =
      V₀ ++ [(h, Lv ++ [retSet φ m (U₀ ++ [(g, Lu)])] ++ Lu)] := by
    simp [removeArc, addTrailingGap_append_singleton, lastGap, List.append_assoc]
  rw [hrem] at hrot'
  obtain ⟨A, B, hAB, hW'₁⟩ := OlsonCentral.cut hrot'
  subst hW'₁
  have hexpand : ∀ (k : ℕ) (x : G),
      x ∈ fullProd φ k [(h, Lv ++ [retSet φ m (U₀ ++ [(g, Lu)])] ++ Lu)] →
      x ∈ fullProd φ (k + m) ([(h, Lv)] ++ (U₀ ++ [(g, Lu)])) := by
    intro k x hx
    obtain ⟨s, hs, ⟨y, hy, rfl⟩ | ⟨k', rfl, y, hy, rfl⟩⟩ := hx
    · simp only [fullProd] at hy
      split_ifs at hy with hk0
      · subst hk0; simp only [Set.mem_singleton_iff] at hy; subst hy
        rw [gapSum_append, gapSum_append, gapSum_singleton] at hs
        obtain ⟨ab, hab, c, hc, rfl⟩ := mem_add.mp hs
        obtain ⟨b, hb, u, hu, rfl⟩ := mem_add.mp hab
        rw [mem_retSet] at hu
        have h1 : φ b ∈ fullProd φ 0 [(h, Lv)] :=
          ⟨b, hb, Or.inl ⟨1, by simp [fullProd], (mul_one _).symm⟩⟩
        have h2 : φ u * φ c ∈ fullProd φ m (U₀ ++ [(g, Lu)]) :=
          (fullProd_eq_intProd_mul_last φ hφ_add m (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _).mpr
            ⟨φ u, hu, c, by simpa [lastGap] using hc, rfl⟩
        have hprod := fullProd_append φ h1 h2
        rw [zero_add] at hprod
        simpa [hφ_add, mul_assoc] using hprod
      · exact hy.elim
    · simp only [fullProd] at hy
      split_ifs at hy with hk0
      · subst hk0; simp only [Set.mem_singleton_iff] at hy; subst hy
        rw [gapSum_append, gapSum_append, gapSum_singleton] at hs
        obtain ⟨ab, hab, c, hc, rfl⟩ := mem_add.mp hs
        obtain ⟨b, hb, u, hu, rfl⟩ := mem_add.mp hab
        rw [mem_retSet] at hu
        have h1 : h * φ b ∈ fullProd φ 1 [(h, Lv)] :=
          ⟨b, hb, Or.inr ⟨0, rfl, 1, by simp [fullProd], by simp⟩⟩
        have h2 : φ u * φ c ∈ fullProd φ m (U₀ ++ [(g, Lu)]) :=
          (fullProd_eq_intProd_mul_last φ hφ_add m (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _).mpr
            ⟨φ u, hu, c, by simpa [lastGap] using hc, rfl⟩
        have hprod := fullProd_append φ h1 h2
        simpa [hφ_add, mul_assoc] using hprod
      · exact hy.elim
  have hqm : (q - 1) * m + m = q * m := by
    rcases q with _ | q
    · omega
    · simp [Nat.succ_mul]
  rcases B.eq_nil_or_concat with rfl | ⟨B₀, eB, rfl⟩
  · simp only [List.append_nil] at hAB
    rw [List.nil_append] at hmem'
    rw [← hAB] at hmem'
    obtain ⟨k₁, k₂, x, y, hk, hx, hy, hxy⟩ := (fullProd_append_iff φ V₀ _ _ _).mp hmem'
    have hy' := hexpand k₂ y hy
    have hprod := fullProd_append φ hx hy'
    rw [← hxy, ← add_assoc, ← hk, hqm] at hprod
    refine ⟨V₀ ++ [(h, Lv)] ++ (U₀ ++ [(g, Lu)]), ?_, by simpa [List.append_assoc] using hprod⟩
    exact hrot.trans List.isRotated_append
  · simp only [List.concat_eq_append] at hAB hmem'
    rw [← List.append_assoc] at hAB
    have hV₀ : V₀ = A ++ B₀ := List.append_inj_left' hAB rfl
    have heB : eB = (h, Lv ++ [retSet φ m (U₀ ++ [(g, Lu)])] ++ Lu) := by
      have := List.append_inj_right' hAB rfl
      simpa using this.symm
    subst hV₀; subst heB
    rw [List.append_assoc] at hmem'
    obtain ⟨k₁, k₂₃, x, yz, hk1, hx, hyz, hxyz⟩ := (fullProd_append_iff φ B₀ _ _ _).mp hmem'
    obtain ⟨k₂, k₃, y, z, hk2, hy, hz, hyz_eq⟩ := (fullProd_append_iff φ [_] A _ _).mp hyz
    have hy' := hexpand k₂ y hy
    have hprod := fullProd_append φ hx (fullProd_append φ hy' hz)
    have hk_tot : k₁ + (k₂ + m + k₃) = q * m := by omega
    rw [hk_tot] at hprod
    have hprod_eq : x * (y * z) = φ a := by rw [← hyz_eq, ← hxyz]
    rw [hprod_eq] at hprod
    refine ⟨B₀ ++ ([(h, Lv)] ++ (U₀ ++ [(g, Lu)]) ++ A), ?_, hprod⟩
    have h1 : W ~r (A ++ B₀ ++ [(h, Lv)]) ++ (U₀ ++ [(g, Lu)]) :=
      hrot.trans List.isRotated_append
    apply h1.trans
    simpa only [List.append_assoc] using
      (List.isRotated_append (l := A) (l' := B₀ ++ [(h, Lv)] ++ U₀ ++ [(g, Lu)]))

lemma admissible_removeArc {φ : ZMod p → G} {χ : G → ZMod p} {q m s : ℕ}
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s)
    {W U V : List (Entry G p)} (hW : Admissible φ q m s W)
    (hrot : W ~r U ++ V) (hflex : Flexible φ m s U) :
    3 ≤ q ∧ Admissible φ (q - 1) m s (removeArc φ m U V) := by
  obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
  have hUVlen : U.length + V.length = W.length := by
    rw [← List.length_append]; exact hrot.perm.length_eq.symm
  have hUlen : U.length = s + 1 := hflex.1
  have hVlen : V.length = (q - 1) * (s + 1) - 1 := by
    have hWlen := hW.1
    have hmul : q * (s + 1) = (q - 1) * (s + 1) + (s + 1) := by
      rcases q with _ | q; · omega
      simp [Nat.succ_mul]
    omega
  have hUne : U ≠ [] := by intro h; simp [h] at hUlen
  have hVne : V ≠ [] := by
    intro h
    rw [h] at hVlen
    simp at hVlen
    have hq1 : 1 ≤ q - 1 := by omega
    have hmul1 : 1 * (s + 1) ≤ (q - 1) * (s + 1) := Nat.mul_le_mul_right _ hq1
    omega
  have hW_UV : nonemptyGaps (U ++ V) := (nonemptyGaps_of_isRotated hrot).mp hW.2.1
  rw [nonemptyGaps, allGaps_append, gapNonempty_append] at hW_UV
  have hne_U_all : gapNonempty (allGaps U) := hW_UV.1
  have hne_V_all : gapNonempty (allGaps V) := hW_UV.2
  have hne_U_int : gapNonempty (intervalGaps U) :=
    (gapNonempty_append.mp (allGaps_eq_intervalGaps_append_lastGap U ▸ hne_U_all)).1
  have hne_U_last : gapNonempty (lastGap U) :=
    (gapNonempty_append.mp (allGaps_eq_intervalGaps_append_lastGap U ▸ hne_U_all)).2
  obtain ⟨hBUne, hBUge⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
    (by omega : s ≤ U.length) hne_U_int
  have hUwt_le : intervalWeight U ≤ p - 2 := by
    have h1 := intervalWeight_le_totalWeight_of_infix (I := U) (W := U ++ V)
      (List.infix_append_left)
    rw [← totalWeight_of_isRotated hrot] at h1
    omega
  have hBU_strict : intervalWeight U < wt (retSet φ m U) := by
    have hge : intervalWeight U ≤ wt (retSet φ m U) := by omega
    have hne : wt (retSet φ m U) ≠ intervalWeight U := hflex.2
    omega
  have hall_rem : allGaps (removeArc φ m U V) = allGaps V ++ [retSet φ m U] ++ lastGap U := by
    simp [removeArc, allGaps_addTrailingGap _ hVne, List.append_assoc]
  have hne_rem : nonemptyGaps (removeArc φ m U V) := by
    rw [nonemptyGaps, hall_rem, gapNonempty_append, gapNonempty_append]
    refine ⟨⟨hne_V_all, ?_⟩, hne_U_last⟩
    intro A hA
    rw [List.mem_singleton.mp hA]
    exact hBUne
  have htw_rem : totalWeight (removeArc φ m U V) =
      totalWeight W - intervalWeight U + wt (retSet φ m U) := by
    have htw_W : totalWeight W = intervalWeight U + gapWeight (lastGap U) + totalWeight V := by
      rw [totalWeight_of_isRotated hrot, totalWeight, allGaps_append,
        allGaps_eq_intervalGaps_append_lastGap, gapWeight_append, gapWeight_append]
      rfl
    have htw_r : totalWeight (removeArc φ m U V) =
        totalWeight V + wt (retSet φ m U) + gapWeight (lastGap U) := by
      rw [totalWeight, hall_rem, gapWeight_append, gapWeight_append]
      simp [gapWeight, totalWeight]
    omega
  have hTsub := circleTargets_removeArc_subset (m := m) hφ_add (by omega : 1 ≤ q) hrot hUne hVne
  have h0not : (0 : ZMod p) ∉ circleTargets φ (q - 1) m (removeArc φ m U V) :=
    fun h => hW.2.2.1 (hTsub h)
  have hadm : Admissible φ (q - 1) m s (removeArc φ m U V) :=
    ⟨by rw [removeArc, addTrailingGap_length, hVlen], hne_rem, h0not, by
      have := hW.2.2.2; omega⟩
  obtain ⟨_, hq1_ge2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hadm
  exact ⟨by omega, hadm⟩

lemma removeArc_comm (φ : ZMod p → G) (m : ℕ) {U V A B X Y : List (Entry G p)}
    (hU : U ≠ []) (hA : A ≠ []) (hXY : X ≠ [] ∨ Y ≠ [])
    (hV : V = X ++ A ++ Y) (hB : B = Y ++ U ++ X) :
    let W₁ := removeArc φ m U V
    let W₂ := removeArc φ m A B
    ∃ (A' V' U' B' : List (Entry G p)),
      W₁ ~r A' ++ V' ∧ IntEq A A' ∧
      W₂ ~r U' ++ B' ∧ IntEq U U' ∧
      removeArc φ m A' V' ~r removeArc φ m U' B' := by
  intro W₁ W₂
  by_cases hY : Y = []
  · subst hY
    have hX : X ≠ [] := hXY.resolve_right (fun h => h rfl)
    simp only [List.append_nil, List.nil_append] at hV hB
    let A' := addTrailingGap ([retSet φ m U] ++ lastGap U) A
    have hW₁ : W₁ = X ++ A' := by
      simp only [W₁, removeArc, hV, addTrailingGap_append_of_ne_nil _ X hA, A']
    have hW₂ : W₂ = U ++ addTrailingGap ([retSet φ m A] ++ lastGap A) X := by
      simp only [W₂, removeArc, hB, addTrailingGap_append_of_ne_nil _ U hX]
    refine ⟨A', X, U, addTrailingGap ([retSet φ m A] ++ lastGap A) X,
      hW₁ ▸ List.isRotated_append, intEq_addTrailingGap _ A,
      hW₂ ▸ .refl _, intEq_refl U, ?_⟩
    have hBA' : retSet φ m A' = retSet φ m A := (retSet_eq_of_intEq φ m (intEq_addTrailingGap _ A)).symm
    have hlA' : lastGap A' = lastGap A ++ [retSet φ m U] ++ lastGap U := by
      simp [A', lastGap_addTrailingGap _ hA, List.append_assoc]
    have hlhs : removeArc φ m A' X =
        addTrailingGap ([retSet φ m A] ++ lastGap A ++ [retSet φ m U] ++ lastGap U) X := by
      simp [removeArc, hBA', hlA', List.append_assoc]
    have hrhs : removeArc φ m U (addTrailingGap ([retSet φ m A] ++ lastGap A) X) =
        addTrailingGap ([retSet φ m A] ++ lastGap A ++ [retSet φ m U] ++ lastGap U) X := by
      simp [removeArc, addTrailingGap_addTrailingGap, List.append_assoc]
    rw [hlhs, hrhs]
  · by_cases hX : X = []
    · subst hX
      simp only [List.nil_append, List.append_nil] at hV hB
      let U' := addTrailingGap ([retSet φ m A] ++ lastGap A) U
      have hW₁ : W₁ = A ++ addTrailingGap ([retSet φ m U] ++ lastGap U) Y := by
        simp only [W₁, removeArc, hV, addTrailingGap_append_of_ne_nil _ A hY]
      have hW₂ : W₂ = Y ++ U' := by
        simp only [W₂, removeArc, hB, addTrailingGap_append_of_ne_nil _ Y hU, U']
      refine ⟨A, addTrailingGap ([retSet φ m U] ++ lastGap U) Y, U', Y,
        hW₁ ▸ .refl _, intEq_refl A,
        hW₂ ▸ List.isRotated_append, intEq_addTrailingGap _ U, ?_⟩
      have hBU' : retSet φ m U' = retSet φ m U := (retSet_eq_of_intEq φ m (intEq_addTrailingGap _ U)).symm
      have hlU' : lastGap U' = lastGap U ++ [retSet φ m A] ++ lastGap A := by
        simp [U', lastGap_addTrailingGap _ hU, List.append_assoc]
      have hlhs : removeArc φ m A (addTrailingGap ([retSet φ m U] ++ lastGap U) Y) =
          addTrailingGap ([retSet φ m U] ++ lastGap U ++ [retSet φ m A] ++ lastGap A) Y := by
        simp [removeArc, addTrailingGap_addTrailingGap, List.append_assoc]
      have hrhs : removeArc φ m U' Y =
          addTrailingGap ([retSet φ m U] ++ lastGap U ++ [retSet φ m A] ++ lastGap A) Y := by
        simp [removeArc, hBU', hlU', List.append_assoc]
      rw [hlhs, hrhs]
    · let Y' := addTrailingGap ([retSet φ m U] ++ lastGap U) Y
      let X' := addTrailingGap ([retSet φ m A] ++ lastGap A) X
      have hW₁ : W₁ = X ++ A ++ Y' := by
        simp only [W₁, removeArc, hV, addTrailingGap_append_of_ne_nil _ (X ++ A) hY, Y']
      have hW₂ : W₂ = Y ++ U ++ X' := by
        simp only [W₂, removeArc, hB, addTrailingGap_append_of_ne_nil _ (Y ++ U) hX, X']
      refine ⟨A, Y' ++ X, U, X' ++ Y, ?_, intEq_refl A, ?_, intEq_refl U, ?_⟩
      · rw [hW₁]
        simpa only [List.append_assoc] using (List.isRotated_append (l := X) (l' := A ++ Y'))
      · rw [hW₂]
        simpa only [List.append_assoc] using (List.isRotated_append (l := Y) (l' := U ++ X'))
      · have hlhs : removeArc φ m A (Y' ++ X) = Y' ++ X' := by
          simp only [removeArc, addTrailingGap_append_of_ne_nil _ Y' hX, X']
        have hrhs : removeArc φ m U (X' ++ Y) = X' ++ Y' := by
          simp only [removeArc, addTrailingGap_append_of_ne_nil _ X' hY, Y']
        rw [hlhs, hrhs]
        exact List.isRotated_append

lemma rigid_arc_flat {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {T : List (Entry G p)}
    (hTne : gapNonempty (intervalGaps T)) (hTwt : intervalWeight T ≤ p - 2)
    (hflat : ∀ E, E <:+: T → ¬ Flexible φ m s E)
    {I : List (Entry G p)} (hI : I <:+: T) (hIlen : I.length = s) :
    val φ m (T.take s) = val φ m I := by
  obtain ⟨l, r, rfl⟩ := hI
  induction l with
  | nil =>
    simp only [List.nil_append]
    rw [List.take_append_of_le_length (by omega : s ≤ I.length), ← hIlen, List.take_length]
  | cons x l ih =>
    let z := l ++ I ++ r
    have hz : s ≤ z.length := by simp only [z, List.length_append]; omega
    have hxz : x :: l ++ I ++ r = x :: z := by simp [z, List.append_assoc]
    rw [hxz] at hTne hTwt hflat ⊢
    have ht : x :: z.take s <:+: x :: z := by
      simpa only [List.take_succ_cons] using (List.take_prefix (s + 1) (x :: z)).isInfix
    have hlt : (x :: z.take s).length = s + 1 := by
      simp only [List.length_cons, List.length_take, Nat.min_eq_left hz]
    have hrig : rigid φ m (x :: z.take s) :=
      Classical.byContradiction fun hnr => hflat _ ht ⟨hlt, hnr⟩
    have ht_ne : gapNonempty (intervalGaps (x :: z.take s)) := by
      have hsub : ∀ A ∈ intervalGaps (x :: z.take s), A ∈ intervalGaps (x :: z) := by
        intro A hA
        have heq : x :: z = (x :: z.take s) ++ z.drop s := by simp [List.take_append_drop]
        have hdrop : (x :: z.take s).dropLast <+: (x :: z).dropLast := by
          rw [heq]
          cases hdz : z.drop s with
          | nil => rw [List.append_nil]
          | cons e rest =>
            rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
            exact (List.dropLast_prefix _).trans (List.prefix_append _ _)
        obtain ⟨k, hk⟩ := hdrop
        simp only [intervalGaps] at hA ⊢
        rw [← hk, List.map_append, List.flatten_append]
        exact List.mem_append_left _ hA
      exact fun A hA => hTne A (hsub A hA)
    have ht_wt : intervalWeight (x :: z.take s) ≤ p - 2 := by
      have heq : x :: z = (x :: z.take s) ++ z.drop s := by simp [List.take_append_drop]
      have hdrop : (x :: z.take s).dropLast <+: (x :: z).dropLast := by
        rw [heq]
        cases hdz : z.drop s with
        | nil => rw [List.append_nil]
        | cons e rest =>
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact (List.dropLast_prefix _).trans (List.prefix_append _ _)
      obtain ⟨k, hk⟩ := hdrop
      have hle : intervalWeight (x :: z.take s) ≤ intervalWeight (x :: z) := by
        simp only [intervalWeight, intervalGaps]
        rw [← hk, List.map_append, List.flatten_append, gapWeight_append]
        omega
      omega
    have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hlt ht_ne ht_wt hrig
    have heq_val : val φ m ((x :: z).take s) = val φ m (z.take s) := by
      have h1 : (x :: z.take s).take s = (x :: z).take s := by
        rw [← List.take_succ_cons, List.take_take, Nat.min_eq_left (by omega)]
      have h2 : (x :: z.take s).tail = z.take s := rfl
      rw [← h1, ← hslide.2.2.2.2.2.2.1, hslide.2.2.2.2.2.2.2, h2]
    have hz_ne_nil : z ≠ [] := by intro h; rw [h] at hz; simp at hz; omega
    have hz_ne : gapNonempty (intervalGaps z) := by
      rw [intervalGaps_cons_of_ne_nil x hz_ne_nil] at hTne
      exact (gapNonempty_append.mp hTne).2
    have hz_wt : intervalWeight z ≤ p - 2 := by
      rw [intervalWeight, intervalGaps_cons_of_ne_nil x hz_ne_nil, gapWeight_append] at hTwt
      unfold intervalWeight; omega
    have hrec := ih hz_ne hz_wt (fun E hE => hflat E (List.infix_cons hE))
    exact heq_val.trans hrec

noncomputable def termVal (φ : ZMod p → G) (m s : ℕ) : List (Entry G p) → ZMod p :=
  (measure (List.length (α := Entry G p))).wf.fix fun W rec =>
    letI := Classical.dec
    if h : ∃ U V, W ~r U ++ V ∧ Flexible φ m s U ∧ (removeArc φ m U V).length < W.length then
      rec (removeArc φ m h.choose h.choose_spec.choose) h.choose_spec.choose_spec.2.2
    else val φ m (W.take s)

lemma termVal_spec (φ : ZMod p → G) (m s : ℕ) (W : List (Entry G p)) :
    (∃ U V, W ~r U ++ V ∧ Flexible φ m s U ∧ termVal φ m s W = termVal φ m s (removeArc φ m U V)) ∨
    (termVal φ m s W = val φ m (W.take s) ∧ ∀ U V, W ~r U ++ V → ¬ Flexible φ m s U) := by
  have heq := WellFounded.fix_eq (measure (List.length (α := Entry G p))).wf
    (fun W rec =>
      letI := Classical.dec
      if h : ∃ U V, W ~r U ++ V ∧ Flexible φ m s U ∧ (removeArc φ m U V).length < W.length then
        rec (removeArc φ m h.choose h.choose_spec.choose) h.choose_spec.choose_spec.2.2
      else val φ m (W.take s)) W
  change termVal φ m s W = _ at heq
  dsimp only at heq
  split_ifs at heq with h
  · exact Or.inl ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, heq⟩
  · refine Or.inr ⟨heq, fun U V hrot hflex => h ⟨U, V, hrot, hflex, ?_⟩⟩
    rw [removeArc, addTrailingGap_length]
    have hlen := hrot.perm.length_eq
    rw [List.length_append, hflex.1] at hlen
    omega

lemma no_move_val {φ : ZMod p → G} {χ : G → ZMod p} {q m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {W : List (Entry G p)} (hW : Admissible φ q m s W)
    (hstop : ∀ U V, W ~r U ++ V → ¬ Flexible φ m s U)
    {Z : List (Entry G p)} (hZ : W ~r Z) :
    val φ m (W.take s) = val φ m (Z.take s) := by
  obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
  have hlen : s < W.length := by
    have h1 := hW.1
    have h2 : 2 * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ hq2
    omega
  refine OlsonCentral.slide (s := s) (f := val φ m) (P := fun c => val φ m (W.take s) = c)
    hlen rfl (fun U V hrot hUlen hprev => ?_) hZ
  have hrig : rigid φ m U := Classical.byContradiction fun hnr => hstop U V hrot ⟨hUlen, hnr⟩
  have hUne : gapNonempty (intervalGaps U) :=
    gapNonempty_interval_of_infix List.infix_append_left ((nonemptyGaps_of_isRotated hrot).mp hW.2.1)
  have hUwt : intervalWeight U ≤ p - 2 := by
    have h1 := intervalWeight_le_totalWeight_of_infix (I := U) (W := U ++ V) List.infix_append_left
    rw [← totalWeight_of_isRotated hrot] at h1
    omega
  have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hUne hUwt hrig
  exact hprev.trans (hslide.2.2.2.2.2.2.1.symm.trans hslide.2.2.2.2.2.2.2)

/-- Lemma 2.2 (Independence of terminal value). -/
lemma prime_confluence {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) :
    ∀ (q : ℕ) (W : List (Entry G p)), Admissible φ q m s W →
      (∀ U V, W ~r U ++ V → Flexible φ m s U →
        ∀ W', W' ~r removeArc φ m U V → termVal φ m s W = termVal φ m s W') ∧
      (∀ T, T <:+: W → W.length ≤ T.length + s →
        (∀ E, E <:+: T → ¬ Flexible φ m s E) → termVal φ m s W = val φ m (T.take s)) ∧
      (∀ W', W ~r W' → termVal φ m s W = termVal φ m s W') := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro W hW
    obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
    have hWlen := hW.1
    have hnext : ∀ U V, W ~r U ++ V → Flexible φ m s U →
        3 ≤ q ∧ Admissible φ (q - 1) m s (removeArc φ m U V) :=
      fun U V hr hf => admissible_removeArc hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hr hf
    have hih : ∀ U V, W ~r U ++ V → Flexible φ m s U →
        (∀ A B, removeArc φ m U V ~r A ++ B → Flexible φ m s A →
          ∀ W', W' ~r removeArc φ m A B →
            termVal φ m s (removeArc φ m U V) = termVal φ m s W') ∧
        (∀ T, T <:+: removeArc φ m U V → (removeArc φ m U V).length ≤ T.length + s →
          (∀ E, E <:+: T → ¬ Flexible φ m s E) →
            termVal φ m s (removeArc φ m U V) = val φ m (T.take s)) ∧
        (∀ W', removeArc φ m U V ~r W' →
          termVal φ m s (removeArc φ m U V) = termVal φ m s W') := by
      intro U V hr hf
      have ⟨hq3, hadm⟩ := hnext U V hr hf
      exact ih (q - 1) (by omega) _ hadm
    have hdisj : ∀ {U V A B X Y}, W ~r U ++ V → Flexible φ m s U →
        W ~r A ++ B → Flexible φ m s A →
        V = X ++ A ++ Y → B = Y ++ U ++ X →
        termVal φ m s (removeArc φ m U V) = termVal φ m s (removeArc φ m A B) := by
      intro U V A B X Y hrU hfU hrA hfA hV hB
      have ⟨hq3, hadm1⟩ := hnext U V hrU hfU
      have hUne : U ≠ [] := by intro h; have := hfU.1; simp [h] at this
      have hAne : A ≠ [] := by intro h; have := hfA.1; simp [h] at this
      have hVlen : V.length = (q - 1) * (s + 1) - 1 := by
        have := hadm1.1; rwa [removeArc, addTrailingGap_length] at this
      have hXY : X ≠ [] ∨ Y ≠ [] := by
        by_contra h
        push Not at h
        rw [h.1, h.2, List.nil_append, List.append_nil] at hV
        have : A.length = V.length := congrArg List.length hV.symm
        have hAl := hfA.1
        have h2d : 2 * (s + 1) ≤ (q - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨A', V', U', B', hr1, hAeq, hr2, hUeq, hr12⟩ :=
        removeArc_comm φ m hUne hAne hXY hV hB
      have hfA' : Flexible φ m s A' := (flexible_iff_of_intEq φ m s hAeq).mp hfA
      have hfU' : Flexible φ m s U' := (flexible_iff_of_intEq φ m s hUeq).mp hfU
      have h1 := (hih U V hrU hfU).1 A' V' hr1 hfA' _ hr12.symm
      have h2 := (hih A B hrA hfA).1 U' B' hr2 hfU' _ (.refl _)
      exact h1.trans h2.symm
    have hlift_rig : ∀ {U V T}, W ~r U ++ V → Flexible φ m s U →
        T <:+: V → V.length ≤ T.length + s → (∀ E, E <:+: T → ¬ Flexible φ m s E) →
        termVal φ m s (removeArc φ m U V) = val φ m (T.take s) := by
      intro U V T hrU hfU hTV hlenT hflatT
      obtain ⟨T', hT'in, hTeq⟩ := exists_infix_intEq_addTrailingGap ([retSet φ m U] ++ lastGap U) hTV
      have hflatT' : ∀ E, E <:+: T' → ¬ Flexible φ m s E := by
        intro E hE hflexE
        obtain ⟨E₀, hE₀in, hEeq⟩ := intEq_infix_transfer (intEq_symm hTeq) hE
        exact hflatT E₀ hE₀in ((flexible_iff_of_intEq φ m s hEeq).mp hflexE)
      have hlenT' : (removeArc φ m U V).length ≤ T'.length + s := by
        rw [removeArc, addTrailingGap_length, ← intEq_length hTeq]; exact hlenT
      have h1 := (hih U V hrU hfU).2.1 T' hT'in hlenT' hflatT'
      exact h1.trans (val_eq_of_intEq φ m (intEq_take (intEq_symm hTeq) s))
    have hoverlap : ∀ {X Y Z T}, Y ≠ [] →
        Flexible φ m s (X ++ Y) → Flexible φ m s (Y ++ Z) →
        W ~r (X ++ Y) ++ (Z ++ T) → W ~r (Y ++ Z) ++ (T ++ X) →
        termVal φ m s (removeArc φ m (X ++ Y) (Z ++ T)) =
          termVal φ m s (removeArc φ m (Y ++ Z) (T ++ X)) := by
      intro X Y Z T hY hf1 hf2 hr1 hr2
      by_cases hTflex : ∃ E, E <:+: T ∧ Flexible φ m s E
      · obtain ⟨E, ⟨l, b, rfl⟩, hfE⟩ := hTflex
        let rest := b ++ X ++ Y ++ Z ++ l
        have hrE : W ~r E ++ rest := by
          apply hr1.trans
          simpa only [rest, List.append_assoc] using
            (List.isRotated_append (l := X ++ Y ++ Z ++ l) (l' := E ++ b))
        have h1 := hdisj hr1 hf1 hrE hfE (X := Z ++ l) (Y := b)
          (by simp [List.append_assoc]) (by simp [rest, List.append_assoc])
        have h2 := hdisj hr2 hf2 hrE hfE (X := l) (Y := b ++ X)
          (by simp [List.append_assoc]) (by simp [rest, List.append_assoc])
        exact h1.trans h2.symm
      · have hflatT : ∀ E, E <:+: T → ¬ Flexible φ m s E := fun E hE hf => hTflex ⟨E, hE, hf⟩
        have h1len := hf1.1
        have h2len := hf2.1
        have hYpos : 0 < Y.length := List.length_pos_iff.mpr hY
        simp only [List.length_append] at h1len h2len
        have h1 := hlift_rig hr1 hf1 List.infix_append_right (by rw [List.length_append]; omega) hflatT
        have h2 := hlift_rig hr2 hf2 List.infix_append_left (by rw [List.length_append]; omega) hflatT
        exact h1.trans h2.symm
    have hagree : ∀ {U V A B}, W ~r U ++ V → Flexible φ m s U →
        W ~r A ++ B → Flexible φ m s A →
        termVal φ m s (removeArc φ m U V) = termVal φ m s (removeArc φ m A B) := by
      intro U V A B hrU hfU hrA hfA
      have ⟨hq3, hadm1⟩ := hnext U V hrU hfU
      have hVlen : V.length = (q - 1) * (s + 1) - 1 := by
        have := hadm1.1; rwa [removeArc, addTrailingGap_length] at this
      have hUlen := hfU.1
      have hAlen := hfA.1
      have h2d : 2 * (s + 1) ≤ (q - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      rcases OlsonCentral.arcs (hrU.symm.trans hrA) (by omega) (by omega) with
        ⟨X, Y, hV, hB⟩ | ⟨X, Y, hU, hB⟩ |
        ⟨X, Y, Z, T, hY, rfl, rfl, rfl, rfl⟩ |
        ⟨X, Y, Z, T, hY, rfl, rfl, rfl, rfl⟩
      · exact hdisj hrU hfU hrA hfA hV hB
      · have hX0 : X = [] := List.eq_nil_of_length_eq_zero (by rw [hU] at hUlen; simp at hUlen; omega)
        have hY0 : Y = [] := List.eq_nil_of_length_eq_zero (by rw [hU] at hUlen; simp at hUlen; omega)
        subst hX0; subst hY0
        simp only [List.nil_append, List.append_nil] at hU hB
        subst hU; subst hB; rfl
      · exact hoverlap hY hfU hfA hrU hrA
      · exact (hoverlap hY hfA hfU hrA hrU).symm
    have hrotRig : ∀ A T, W ~r A ++ T → A.length ≤ s →
        (∀ E, E <:+: T → ¬ Flexible φ m s E) → termVal φ m s W = val φ m (T.take s) := by
      intro A T hrAT hAlen hflatT
      rcases termVal_spec φ m s W with ⟨U, V, hrU, hfU, heq⟩ | ⟨heq, hstop⟩
      · rw [heq]
        have ⟨hq3, hadm1⟩ := hnext U V hrU hfU
        have hVlen : V.length = (q - 1) * (s + 1) - 1 := by
          have := hadm1.1; rwa [removeArc, addTrailingGap_length] at this
        have h2d : 2 * (s + 1) ≤ (q - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨Z, hZT, hZV, hlenZ⟩ := OlsonCentral.trim_rigid (s := s) (hrU.symm.trans hrAT)
          hfU.1 hAlen (by omega) (fun hUT => hflatT U hUT hfU)
        have hZflat : ∀ E, E <:+: Z → ¬ Flexible φ m s E := fun E hE => hflatT E (hE.trans hZT)
        have h1 := hlift_rig hrU hfU hZV hlenZ hZflat
        have hTne : gapNonempty (intervalGaps T) :=
          gapNonempty_interval_of_infix List.infix_append_right ((nonemptyGaps_of_isRotated hrAT).mp hW.2.1)
        have hTwt : intervalWeight T ≤ p - 2 := by
          have hle := intervalWeight_le_totalWeight_of_infix (I := T) (W := A ++ T) List.infix_append_right
          rw [← totalWeight_of_isRotated hrAT] at hle
          omega
        have hZlen : s ≤ Z.length := by omega
        have h2 := rigid_arc_flat hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hTne hTwt hflatT
          ((List.take_prefix s Z).isInfix.trans hZT) (by rw [List.length_take, Nat.min_eq_left hZlen])
        exact h1.trans h2.symm
      · rw [heq]
        have hTlen : s ≤ T.length := by
          have := hrAT.perm.length_eq
          rw [List.length_append] at this
          have h2d : 2 * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ hq2
          omega
        have hnm := no_move_val hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hstop
          (hrAT.trans List.isRotated_append)
        rwa [List.take_append_of_le_length hTlen] at hnm
    have hmoves : ∀ U V, W ~r U ++ V → Flexible φ m s U →
        ∀ W', W' ~r removeArc φ m U V → termVal φ m s W = termVal φ m s W' := by
      intro U V hrU hfU W' hrW'
      rcases termVal_spec φ m s W with ⟨U₀, V₀, hr₀, hf₀, heq⟩ | ⟨_, hstop⟩
      · exact heq.trans ((hagree hr₀ hf₀ hrU hfU).trans ((hih U V hrU hfU).2.2 W' hrW'.symm))
      · exact (hstop U V hrU hfU).elim
    refine ⟨hmoves, ?_, ?_⟩
    · rintro T ⟨X, Y, rfl⟩ hlenT hflatT
      have hr : X ++ T ++ Y ~r (Y ++ X) ++ T := by
        simpa only [List.append_assoc] using (List.isRotated_append (l := X ++ T) (l' := Y))
      exact hrotRig (Y ++ X) T hr (by simp only [List.length_append] at hlenT ⊢; omega) hflatT
    · intro W' hrW'
      rcases termVal_spec φ m s W' with ⟨U, V, hrU, hfU, heq⟩ | ⟨heq, hstop⟩
      · exact (hmoves U V (hrW'.trans hrU) hfU _ (.refl _)).trans heq.symm
      · have hflat : ∀ E, E <:+: W' → ¬ Flexible φ m s E := by
          rintro E ⟨X, Y, rfl⟩
          apply hstop E (Y ++ X)
          simpa only [List.append_assoc] using (List.isRotated_append (l := X) (l' := E ++ Y))
        exact (hrotRig [] W' (by simpa only [List.nil_append] using hrW') (by simp) hflat).trans heq.symm

lemma good_iff_of_rigid {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {U : List (Entry G p)} (hUlen : U.length = s + 1)
    (hUne : gapNonempty (intervalGaps U)) (hUwt : intervalWeight U ≤ p - 2)
    (hrig : rigid φ m U) {c : ZMod p} :
    good φ m c (U.take s) ↔ good φ m c U.tail := by
  have hUne_nil : U ≠ [] := by intro h; simp [h] at hUlen
  rcases List.exists_cons_of_ne_nil hUne_nil with ⟨⟨g₀, L₀⟩, J₀, hUcons⟩
  rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUconcat⟩
  · exact (hUne_nil h0).elim
  rw [List.concat_eq_append] at hUconcat
  let I := U.take s
  let J := U.tail
  have hIeq : I = I₀ := by
    have hI₀len : I₀.length = s := by have := congrArg List.length hUconcat; simp at this; omega
    simp [I, hUconcat, List.take_left' hI₀len]
  have hJeq : J = J₀ := by simp [J, hUcons]
  have hJlen : J.length = s := by simp [J, hUlen]
  have hJne : J ≠ [] := by intro h; rw [h] at hJlen; simp at hJlen; omega
  have hIlen : I.length = s := by simp [I, hUlen]
  have hIne : I ≠ [] := by intro h; rw [h] at hIlen; simp at hIlen; omega
  have hgaps_R : intervalGaps U = intervalGaps I ++ lastGap I := by
    rw [hUconcat, intervalGaps_append_singleton, ← hIeq, allGaps_eq_intervalGaps_append_lastGap]
  have hgaps_L : intervalGaps U = L₀ ++ intervalGaps J := by
    rw [hUcons, intervalGaps_cons_of_ne_nil _ (hJeq ▸ hJne), hJeq]
  have hne_I : gapNonempty (intervalGaps I) := (gapNonempty_append.mp (hgaps_R ▸ hUne)).1
  have hne_R : gapNonempty (lastGap I) := (gapNonempty_append.mp (hgaps_R ▸ hUne)).2
  have hne_L : gapNonempty L₀ := (gapNonempty_append.mp (hgaps_L ▸ hUne)).1
  have hne_J : gapNonempty (intervalGaps J) := (gapNonempty_append.mp (hgaps_L ▸ hUne)).2
  have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hUne hUwt hrig
  dsimp only at hslide
  have hhead : (U.head hUne_nil).2 = L₀ := by simp [hUcons]
  let L := gapSum L₀
  let R := gapSum (lastGap I)
  have hEqR : retSet φ m I + R = retSet φ m U := hslide.1
  have hEqL : L + retSet φ m J = retSet φ m U := by simpa [L, hhead] using hslide.2.1
  have hBIwt : wt (retSet φ m I) = intervalWeight I := hslide.2.2.1
  have hBJwt : wt (retSet φ m J) = intervalWeight J := hslide.2.2.2.1
  have hRwt : wt R = gapWeight (lastGap I) := hslide.2.2.2.2.1
  have hLwt : wt L = gapWeight L₀ := by simpa [L, hhead] using hslide.2.2.2.2.2.1
  obtain ⟨hBIne, _⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
    (by omega : s ≤ I.length) hne_I
  obtain ⟨hBJne, _⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
    (by omega : s ≤ J.length) hne_J
  have hLne : L.Nonempty := gapSum_nonempty hne_L
  have hRne : R.Nonempty := gapSum_nonempty hne_R
  have hDUne : (intervalSum U).Nonempty := gapSum_nonempty hUne
  have hDIne : (intervalSum I).Nonempty := gapSum_nonempty hne_I
  have hDJne : (intervalSum J).Nonempty := gapSum_nonempty hne_J
  have hBUne : (retSet φ m U).Nonempty := hEqR ▸ hBIne.add hRne
  have hBUlt : (retSet φ m U).card < p := by
    have := card_pos.mpr hBUne; have h1 : wt (retSet φ m U) = intervalWeight U := hrig
    unfold wt at h1; omega
  have hDU_R : intervalSum U = intervalSum I + R := by
    simp only [intervalSum, hgaps_R, gapSum_append, R]
  have hDU_L : intervalSum U = L + intervalSum J := by
    simp only [intervalSum, hgaps_L, gapSum_append, L]
  have hwt_R_eq : intervalWeight U = intervalWeight I + gapWeight (lastGap I) := by
    simp only [intervalWeight, hgaps_R, gapWeight_append]
  have hwt_L_eq : intervalWeight U = gapWeight L₀ + intervalWeight J := by
    simp only [intervalWeight, hgaps_L, gapWeight_append]
  have hcard_shift : ∀ (S : Finset (ZMod p)), ({c} + S).card = S.card := by
    intro S
    have h1 : ({c} : Finset (ZMod p)) + S = S.image (· + c) := by
      ext z; simp only [mem_add, mem_singleton, mem_image]
      constructor
      · rintro ⟨_, rfl, x, hx, rfl⟩; exact ⟨x, hx, add_comm _ _⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨c, rfl, x, hx, add_comm _ _⟩
    rw [h1, card_image_of_injective _ (add_left_injective c)]
  have hgood_iff : ∀ (S : List (Entry G p)),
      good φ m c S ↔ ({c} : Finset (ZMod p)) + intervalSum S ⊆ retSet φ m S := by
    intro S
    constructor
    · intro hg z hz
      obtain ⟨_, hc', x, hx, rfl⟩ := mem_add.mp hz
      rw [mem_singleton.mp hc']; exact hg x hx
    · intro hsub x hx
      exact hsub (add_mem_add (mem_singleton_self c) hx)
  constructor
  · intro hgI
    have hsubI : ({c} : Finset (ZMod p)) + intervalSum I ⊆ retSet φ m I := (hgood_iff I).mp hgI
    have hsubU : ({c} : Finset (ZMod p)) + intervalSum U ⊆ retSet φ m U := by
      rw [hDU_R, ← add_assoc, ← hEqR]
      exact add_subset_add_right hsubI
    have hDUge : min (p - 1) (intervalWeight U) ≤ wt (intervalSum U) := wt_gapSum_ge hUne
    have heqU : ({c} : Finset (ZMod p)) + intervalSum U = retSet φ m U := by
      apply eq_of_subset_of_card_le hsubU
      have h1 := hcard_shift (intervalSum U)
      have h2 := card_pos.mpr hDUne
      have h3 := card_pos.mpr hBUne
      have h4 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hDUge h4; omega
    have heqL_sum : L + (({c} : Finset (ZMod p)) + intervalSum J) = L + retSet φ m J := by
      have : L + (({c} : Finset (ZMod p)) + intervalSum J) = ({c} : Finset (ZMod p)) + (L + intervalSum J) := by
        rw [← add_assoc, add_comm L {c}, add_assoc]
      rw [this, ← hDU_L, heqU, hEqL]
    have hmin1 : (L + (({c} : Finset (ZMod p)) + intervalSum J)).card =
        L.card + (({c} : Finset (ZMod p)) + intervalSum J).card - 1 := by
      have hDJge : min (p - 1) (intervalWeight J) ≤ wt (intervalSum J) := wt_gapSum_ge hne_J
      have hadd := wt_add_ge hLne ((singleton_nonempty c).add hDJne)
      rw [heqL_sum, hEqL] at hadd ⊢
      have h1 := hcard_shift (intervalSum J)
      have h2 := card_pos.mpr hLne
      have h3 := card_pos.mpr hDJne
      have h4 := card_pos.mpr hBUne
      have h5 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hDJge hadd hLwt h5; omega
    have hmin2 : (L + retSet φ m J).card = L.card + (retSet φ m J).card - 1 := by
      rw [hEqL]
      have h1 := card_pos.mpr hLne
      have h2 := card_pos.mpr hBJne
      have h3 := card_pos.mpr hBUne
      have h4 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hLwt hBJwt h4; omega
    have hcancel := minimal_cancel hLne ((singleton_nonempty c).add hDJne) hBJne
      hmin1 hmin2 (by rw [heqL_sum, hEqL]; exact hBUlt) heqL_sum
    exact (hgood_iff J).mpr (le_of_eq hcancel)
  · intro hgJ
    have hsubJ : ({c} : Finset (ZMod p)) + intervalSum J ⊆ retSet φ m J := (hgood_iff J).mp hgJ
    have hsubU : ({c} : Finset (ZMod p)) + intervalSum U ⊆ retSet φ m U := by
      rw [hDU_L, ← add_assoc, add_comm {c} L, add_assoc, ← hEqL]
      exact add_subset_add_left hsubJ
    have hDUge : min (p - 1) (intervalWeight U) ≤ wt (intervalSum U) := wt_gapSum_ge hUne
    have heqU : ({c} : Finset (ZMod p)) + intervalSum U = retSet φ m U := by
      apply eq_of_subset_of_card_le hsubU
      have h1 := hcard_shift (intervalSum U)
      have h2 := card_pos.mpr hDUne
      have h3 := card_pos.mpr hBUne
      have h4 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hDUge h4; omega
    have heqR_sum : R + (({c} : Finset (ZMod p)) + intervalSum I) = R + retSet φ m I := by
      have : R + (({c} : Finset (ZMod p)) + intervalSum I) = ({c} : Finset (ZMod p)) + (intervalSum I + R) := by
        rw [add_comm R, add_assoc]
      rw [this, ← hDU_R, heqU, ← hEqR, add_comm]
    have hmin1 : (R + (({c} : Finset (ZMod p)) + intervalSum I)).card =
        R.card + (({c} : Finset (ZMod p)) + intervalSum I).card - 1 := by
      have hDIge : min (p - 1) (intervalWeight I) ≤ wt (intervalSum I) := wt_gapSum_ge hne_I
      have hadd := wt_add_ge hRne ((singleton_nonempty c).add hDIne)
      rw [heqR_sum, add_comm R, hEqR] at hadd ⊢
      have h1 := hcard_shift (intervalSum I)
      have h2 := card_pos.mpr hRne
      have h3 := card_pos.mpr hDIne
      have h4 := card_pos.mpr hBUne
      have h5 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hDIge hadd hRwt h5; omega
    have hmin2 : (R + retSet φ m I).card = R.card + (retSet φ m I).card - 1 := by
      rw [add_comm R, hEqR]
      have h1 := card_pos.mpr hRne
      have h2 := card_pos.mpr hBIne
      have h3 := card_pos.mpr hBUne
      have h4 : wt (retSet φ m U) = intervalWeight U := hrig
      unfold wt at hRwt hBIwt h4; omega
    have hcancel := minimal_cancel hRne ((singleton_nonempty c).add hDIne) hBIne
      hmin1 hmin2 (by rw [heqR_sum, add_comm R, hEqR]; exact hBUlt) heqR_sum
    exact (hgood_iff I).mpr (le_of_eq hcancel)

lemma card_gapSum_eq_one_of_gapWeight_zero {L : List (Finset (ZMod p))}
    (hL : gapNonempty L) (hw : gapWeight L = 0) : (gapSum L).card = 1 := by
  induction L with
  | nil => simp [gapSum]
  | cons A L ih =>
    have hA : A.Nonempty := hL A (List.mem_cons_self ..)
    have hL' : gapNonempty L := fun B hB => hL B (List.mem_cons_of_mem _ hB)
    rw [gapWeight_cons] at hw
    have hA1 : A.card = 1 := by have := card_pos.mpr hA; unfold wt at hw; omega
    have hL1 : (gapSum L).card = 1 := ih hL' (by omega)
    obtain ⟨a, ha⟩ := card_eq_one.mp hA1
    obtain ⟨b, hb⟩ := card_eq_one.mp hL1
    rw [gapSum_cons, ha, hb]
    have : ({a} : Finset (ZMod p)) + {b} = {a + b} := by ext z; simp [mem_add]
    rw [this, card_singleton]

lemma isAP_allSum_of_all_AP {δ : ZMod p} (hδ : δ ≠ 0) :
    ∀ (E : List (Entry G p)),
      (∀ e ∈ E, gapNonempty e.2 ∧ wt (gapSum e.2) = gapWeight e.2 ∧ IsAP (gapSum e.2) δ) →
      1 + totalWeight E ≤ p →
      IsAP (allSum E) δ ∧ wt (allSum E) = totalWeight E := by
  intro E
  induction E with
  | nil =>
    intro _ _
    exact ⟨isAP_singleton 0 δ, by simp [allSum, allGaps, gapSum, totalWeight, gapWeight, wt]⟩
  | cons e rest ih =>
    intro hall hle
    have he := hall e (List.mem_cons_self ..)
    have hrest := ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) (by
      simp only [totalWeight, allGaps_cons, gapWeight_append] at hle ⊢; omega)
    have h1 : (gapSum e.2).Nonempty := gapSum_nonempty he.1
    have h2 : (allSum rest).Nonempty := gapSum_nonempty (fun A hA => by
      simp only [allGaps, List.mem_flatten, List.mem_map] at hA
      obtain ⟨L, ⟨e', he', rfl⟩, hAL⟩ := hA
      exact (hall e' (List.mem_cons_of_mem _ he')).1 A hAL)
    have hcard_sum : (gapSum e.2).card + (allSum rest).card - 1 ≤ p := by
      have ha := card_pos.mpr h1
      have hb := card_pos.mpr h2
      have hw1 := he.2.1
      have hw2 := hrest.2
      simp only [totalWeight, allGaps_cons, gapWeight_append] at hle
      unfold wt at hw1 hw2
      unfold totalWeight at hw2
      omega
    have hadd_ap : IsAP (gapSum e.2 + allSum rest) δ :=
      isAP_add hδ h1 h2 he.2.2 hrest.1 hcard_sum
    have hcard_eq : (gapSum e.2 + allSum rest).card = (gapSum e.2).card + (allSum rest).card - 1 := by
      obtain ⟨a, ha⟩ := he.2.2
      obtain ⟨b, hb⟩ := hrest.1
      have hsum : gapSum e.2 + allSum rest = AP (a + b) ((gapSum e.2).card + (allSum rest).card - 1) δ := by
        conv_lhs => rw [ha, hb]
        exact isAP_add_AP (card_pos.mpr h1) (card_pos.mpr h2)
      rw [hsum, card_AP hδ hcard_sum]
    have hsum_eq : allSum (e :: rest) = gapSum e.2 + allSum rest := by
      simp [allSum, allGaps_cons, gapSum_append]
    rw [hsum_eq]
    refine ⟨hadd_ap, ?_⟩
    have ha := card_pos.mpr h1
    have hb := card_pos.mpr h2
    have hw1 := he.2.1
    have hw2 := hrest.2
    simp only [totalWeight, allGaps_cons, gapWeight_append]
    unfold wt at hw1 hw2 ⊢
    unfold totalWeight at hw2
    omega

/-- Lemma 2.3 (Goodness on a rigid circle). -/
lemma prime_rigid {φ : ZMod p → G} {χ : G → ZMod p} {q m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {W : List (Entry G p)} (hW : Admissible φ q m s W)
    (hstop : ∀ U V, W ~r U ++ V → ¬ Flexible φ m s U) :
    ∀ W', W ~r W' → good φ m (termVal φ m s W) (W'.take s) := by
  obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
  have hWlen := hW.1
  have h2d : 2 * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ hq2
  have hlen_gt : s < W.length := by omega
  have hterm : termVal φ m s W = val φ m (W.take s) := by
    rcases termVal_spec φ m s W with ⟨U, V, hr, hf, _⟩ | ⟨heq, _⟩
    · exact (hstop U V hr hf).elim
    · exact heq
  let c := termVal φ m s W
  have hval_all : ∀ W', W ~r W' → val φ m (W'.take s) = c := by
    intro W' hr
    exact (no_move_val hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hstop hr).symm.trans hterm.symm
  have hrig_step : ∀ U V, W ~r U ++ V → U.length = s + 1 →
      rigid φ m U ∧ gapNonempty (intervalGaps U) ∧ intervalWeight U ≤ p - 2 := by
    intro U V hr hUlen
    refine ⟨Classical.byContradiction fun hnr => hstop U V hr ⟨hUlen, hnr⟩,
      gapNonempty_interval_of_infix List.infix_append_left ((nonemptyGaps_of_isRotated hr).mp hW.2.1), ?_⟩
    have hle := intervalWeight_le_totalWeight_of_infix (I := U) (W := U ++ V) List.infix_append_left
    rw [← totalWeight_of_isRotated hr] at hle
    omega
  by_cases hzero : ∃ W₀, W ~r W₀ ∧ intervalWeight (W₀.take s) = 0
  · obtain ⟨W₀, hr₀, hw₀⟩ := hzero
    have hW₀len : W₀.length = W.length := hr₀.perm.length_eq.symm
    let U₀ := W₀.take (s + 1)
    let V₀ := W₀.drop (s + 1)
    have hrU₀ : W ~r U₀ ++ V₀ := by simpa [U₀, V₀, List.take_append_drop] using hr₀
    have hU₀len : U₀.length = s + 1 := by simp [U₀, hW₀len]; omega
    obtain ⟨hrig₀, hne₀, hwt₀⟩ := hrig_step U₀ V₀ hrU₀ hU₀len
    have hslide₀ := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hU₀len hne₀ hwt₀ hrig₀
    have hI₀eq : U₀.take s = W₀.take s := by
      simp [U₀, List.take_take, Nat.min_eq_left (by omega : s ≤ s + 1)]
    let I₀ := W₀.take s
    have hI₀ne : gapNonempty (intervalGaps I₀) :=
      gapNonempty_interval_of_infix (List.take_prefix s W₀).isInfix ((nonemptyGaps_of_isRotated hr₀).mp hW.2.1)
    have hBIwt0 : wt (retSet φ m I₀) = 0 := by
      have h1 := hslide₀.2.2.1; rw [hI₀eq] at h1
      change wt (retSet φ m I₀) = intervalWeight I₀ at h1
      change intervalWeight I₀ = 0 at hw₀
      omega
    obtain ⟨hBIne, _⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
      (by simp [I₀, hW₀len]; omega : s ≤ I₀.length) hI₀ne
    have hBI1 : (retSet φ m I₀).card = 1 := by have := card_pos.mpr hBIne; unfold wt at hBIwt0; omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hBI1
    have hDI1 : (intervalSum I₀).card = 1 := card_gapSum_eq_one_of_gapWeight_zero hI₀ne hw₀
    obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hDI1
    have hmean_DI : mean (intervalSum I₀) = intervalMeans I₀ := by
      have hDI1' : (gapSum (intervalGaps I₀)).card = 1 := hDI1
      have hw₀' : gapWeight (intervalGaps I₀) = 0 := hw₀
      apply mean_gapSum_of_minimal hp_odd hI₀ne (by rw [hDI1']; omega)
      simp [wt, hDI1', hw₀']
    have hval₀ : val φ m I₀ = c := hval_all W₀ hr₀
    have hbx : b = c + x₀ := by
      have h1 : mean (retSet φ m I₀) = b := by rw [hb, mean_singleton]
      have h2 : intervalMeans I₀ = x₀ := by rw [← hmean_DI, hx₀, mean_singleton]
      unfold val at hval₀
      rw [h1, h2] at hval₀
      linear_combination hval₀
    have hgood₀ : good φ m c I₀ := by
      intro x hx
      rw [hx₀, mem_singleton] at hx
      subst hx
      rw [← hbx, hb]
      exact mem_singleton_self b
    intro W' hr'
    exact OlsonCentral.slide (s := s) (f := id) (P := good φ m c) (by omega : s < W₀.length) hgood₀
      (fun U V hrU hUlen hgU => by
        obtain ⟨hrig, hne, hwt⟩ := hrig_step U V (hr₀.trans hrU) hUlen
        exact (good_iff_of_rigid hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1
          hUlen hne hwt hrig).mp hgU)
      (hr₀.symm.trans hr')
  · push Not at hzero
    have hpos_int : ∀ W', W ~r W' → 1 ≤ intervalWeight (W'.take s) := fun W' hr =>
      Nat.pos_of_ne_zero (hzero W' hr)
    have hUwt_le : ∀ U V, W ~r U ++ V → U.length = s + 1 → intervalWeight U ≤ p - 3 := by
      intro U V hr hUlen
      have hVlen : s ≤ V.length := by
        have := hr.perm.length_eq; rw [List.length_append, hUlen] at this; omega
      have hVrot : W ~r V ++ U := hr.trans List.isRotated_append
      have hVpos : 1 ≤ intervalWeight (V.take s) := by
        have h1 := hpos_int (V ++ U) hVrot
        rwa [List.take_append_of_le_length hVlen] at h1
      have hleU : intervalWeight U ≤ totalWeight U := by
        simp only [totalWeight, intervalWeight, allGaps_eq_intervalGaps_append_lastGap, gapWeight_append]
        omega
      have hleV : intervalWeight (V.take s) ≤ totalWeight V :=
        intervalWeight_le_totalWeight_of_infix (List.take_prefix s V).isInfix
      have hsum : totalWeight U + totalWeight V = totalWeight W := by
        rw [totalWeight_of_isRotated hr]
        simp only [totalWeight, allGaps_append, gapWeight_append]
      omega
    have hBI_bounds : ∀ W', W ~r W' →
        2 ≤ (retSet φ m (W'.take s)).card ∧ (retSet φ m (W'.take s)).card ≤ p - 2 := by
      intro W' hr
      have hW'len : W'.length = W.length := hr.perm.length_eq.symm
      let U := W'.take (s + 1)
      let V := W'.drop (s + 1)
      have hrU : W ~r U ++ V := by simpa [U, V, List.take_append_drop] using hr
      have hUlen : U.length = s + 1 := by simp [U, hW'len]; omega
      obtain ⟨hrig, hne, hwt⟩ := hrig_step U V hrU hUlen
      have hU3 := hUwt_le U V hrU hUlen
      have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hne hwt hrig
      have hIeq : U.take s = W'.take s := by
        simp [U, List.take_take, Nat.min_eq_left (by omega : s ≤ s + 1)]
      have hBIwt : wt (retSet φ m (W'.take s)) = intervalWeight (W'.take s) := by
        simpa [hIeq] using hslide.2.2.1
      have hpos := hpos_int W' hr
      have hle : intervalWeight (W'.take s) ≤ intervalWeight U := by
        have h1 := intervalWeight_le_totalWeight_of_infix (I := W'.take s) (W := U)
          (by rw [← hIeq]; exact (List.take_prefix s U).isInfix)
        -- directly use hslide!
        have hUne_nil : U ≠ [] := by intro h; simp [h] at hUlen
        rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUc⟩
        · exact (hUne_nil h0).elim
        rw [List.concat_eq_append] at hUc
        have hI₀ : W'.take s = I₀ := by
          have : I₀.length = s := by have := congrArg List.length hUc; simp at this; omega
          rw [← hIeq, hUc, List.take_left' this]
        conv_rhs => rw [hUc, intervalWeight, intervalGaps_append_singleton, ← hI₀,
          allGaps_eq_intervalGaps_append_lastGap, gapWeight_append]
        unfold intervalWeight; omega
      obtain ⟨hBIne, _⟩ := retSet_nonempty_and_wt_ge hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin
        (by simp [hW'len]; omega : s ≤ (W'.take s).length)
        (gapNonempty_interval_of_infix (List.take_prefix s W').isInfix ((nonemptyGaps_of_isRotated hr).mp hW.2.1))
      have hcard_pos := card_pos.mpr hBIne
      unfold wt at hBIwt
      omega
    -- Find an entry e₀ in W with positive gap weight
    have hex_e0 : ∃ e₀ ∈ W, 1 ≤ gapWeight e₀.2 := by
      by_contra hall0
      push Not at hall0
      have htw_zero : ∀ L : List (Entry G p), (∀ e ∈ L, gapWeight e.2 = 0) → totalWeight L = 0 := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro h0
          rw [totalWeight, allGaps_cons, gapWeight_append]
          have h1 := h0 e (List.mem_cons_self ..)
          have h2 := ih (fun e' he' => h0 e' (List.mem_cons_of_mem _ he'))
          unfold totalWeight at h2; omega
      have htw0 : totalWeight W = 0 := htw_zero W (fun e he => by have := hall0 e he; omega)
      have h1 := hpos_int W (.refl W)
      have h2 := intervalWeight_le_totalWeight_of_infix (I := W.take s) (W := W) (List.take_prefix s W).isInfix
      omega
    obtain ⟨e₀, he₀, hge0⟩ := hex_e0
    obtain ⟨pref, suf, hWsplit⟩ := List.append_of_mem he₀
    let W₀ := e₀ :: (suf ++ pref)
    have hr₀ : W ~r W₀ := by
      rw [hWsplit]
      simpa only [W₀, List.cons_append, List.append_assoc] using
        (List.isRotated_append (l := pref) (l' := e₀ :: suf))
    have hW₀len : W₀.length = W.length := hr₀.perm.length_eq.symm
    let U₀ := W₀.take (s + 1)
    let V₀ := W₀.drop (s + 1)
    have hrU₀ : W ~r U₀ ++ V₀ := by simpa [U₀, V₀, List.take_append_drop] using hr₀
    have hU₀len : U₀.length = s + 1 := by simp [U₀, hW₀len]; omega
    obtain ⟨hrig₀, hne₀, hwt₀⟩ := hrig_step U₀ V₀ hrU₀ hU₀len
    have hU₀3 := hUwt_le U₀ V₀ hrU₀ hU₀len
    have hslide₀ := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hU₀len hne₀ hwt₀ hrig₀
    have hU₀head : (U₀.head (by intro h; simp [h] at hU₀len)).2 = e₀.2 := by
      simp [U₀, W₀]
    have hL₀card : 2 ≤ (gapSum e₀.2).card := by
      have h1 := hslide₀.2.2.2.2.2.1
      rw [hU₀head] at h1
      have hne_e0 : gapNonempty e₀.2 := by
        have hW₀ne := (nonemptyGaps_of_isRotated hr₀).mp hW.2.1
        rw [nonemptyGaps, allGaps_cons] at hW₀ne
        exact (gapNonempty_append.mp hW₀ne).1
      have hpos := card_pos.mpr (gapSum_nonempty hne_e0)
      unfold wt at h1; omega
    have hJ₀rot : W ~r U₀.tail ++ (V₀ ++ [e₀]) := by
      have hU₀cons : U₀ = e₀ :: U₀.tail := by simp [U₀, W₀]
      apply hrU₀.trans
      conv_lhs => rw [hU₀cons, List.cons_append]
      simpa only [List.singleton_append, List.append_assoc] using
        (List.isRotated_append (l := [e₀]) (l' := U₀.tail ++ V₀))
    have hJ₀take : (U₀.tail ++ (V₀ ++ [e₀])).take s = U₀.tail := by
      have hlen : U₀.tail.length = s := by simp [hU₀len]
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    have hJ₀bounds : 2 ≤ (retSet φ m U₀.tail).card ∧ (retSet φ m U₀.tail).card ≤ p - 2 := by
      have := hBI_bounds _ hJ₀rot
      rwa [hJ₀take] at this
    have hBU₀le : (retSet φ m U₀).card ≤ p - 2 := by
      have h1 : wt (retSet φ m U₀) = intervalWeight U₀ := hrig₀
      have hpos : 1 ≤ (retSet φ m U₀).card := by
        have := hslide₀.2.1; rw [← this]
        exact card_pos.mpr ((gapSum_nonempty (by
          have hW₀ne := (nonemptyGaps_of_isRotated hr₀).mp hW.2.1
          rw [nonemptyGaps, allGaps_cons] at hW₀ne
          rw [hU₀head]; exact (gapNonempty_append.mp hW₀ne).1)).add (card_pos.mp (by omega)))
      unfold wt at h1; omega
    have hL₀add : gapSum e₀.2 + retSet φ m U₀.tail = retSet φ m U₀ := by
      simpa [hU₀head] using hslide₀.2.1
    have hL₀min : (gapSum e₀.2 + retSet φ m U₀.tail).card =
        (gapSum e₀.2).card + (retSet φ m U₀.tail).card - 1 := by
      rw [hL₀add]
      have h1 := hslide₀.2.2.2.1
      have h2 := hslide₀.2.2.2.2.2.1
      rw [hU₀head] at h2
      have h3 : wt (retSet φ m U₀) = intervalWeight U₀ := hrig₀
      have hU₀cons : U₀ = e₀ :: U₀.tail := by simp [U₀, W₀]
      have hJ₀ne : U₀.tail ≠ [] := by
        intro h
        have hlen : U₀.tail.length = s := by simp [hU₀len]
        rw [h] at hlen; simp at hlen; omega
      have hwt_split : intervalWeight U₀ = gapWeight e₀.2 + intervalWeight U₀.tail := by
        conv_lhs => rw [hU₀cons]
        simp only [intervalWeight, intervalGaps_cons_of_ne_nil e₀ hJ₀ne, gapWeight_append]
      have hposU : 1 ≤ (retSet φ m U₀).card := by
        rw [← hL₀add]
        exact card_pos.mpr ((card_pos.mp (by omega)).add (card_pos.mp (by omega)))
      unfold wt at h1 h2 h3; omega
    obtain ⟨δ, hδ, hAP_L₀, hAP_J₀⟩ := vosper hp_odd hL₀card hJ₀bounds.1 (hL₀add.symm ▸ hBU₀le) hL₀min
    -- Helper: propagate AP along one rigid step U (I -> U -> J) and also deduce IsAP L δ
    have hstep_ap : ∀ U V, W ~r U ++ V → ∀ (hUlen : U.length = s + 1),
        IsAP (retSet φ m (U.take s)) δ →
        IsAP (retSet φ m U) δ ∧ IsAP (retSet φ m U.tail) δ ∧
        IsAP (gapSum (U.head (by intro h; simp [h] at hUlen)).2) δ ∧
        wt (gapSum (U.head (by intro h; simp [h] at hUlen)).2) =
          gapWeight (U.head (by intro h; simp [h] at hUlen)).2 := by
      intro U V hrU hUlen hAP_I
      obtain ⟨hrig, hne, hwt⟩ := hrig_step U V hrU hUlen
      have hU3 := hUwt_le U V hrU hUlen
      have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hne hwt hrig
      have hIbounds : 2 ≤ (retSet φ m (U.take s)).card ∧ (retSet φ m (U.take s)).card ≤ p - 2 := by
        have h1 := hBI_bounds (U ++ V) hrU
        rwa [List.take_append_of_le_length (by omega)] at h1
      have hU_ne_nil : U ≠ [] := by intro h; simp [h] at hUlen
      rcases List.exists_cons_of_ne_nil hU_ne_nil with ⟨eU, JU, hUcons⟩
      have hJrot : W ~r U.tail ++ (V ++ [eU]) := by
        apply hrU.trans
        rw [hUcons, List.cons_append]
        simpa only [List.singleton_append, List.append_assoc, List.tail_cons] using
          (List.isRotated_append (l := [eU]) (l' := JU ++ V))
      have hJtake : (U.tail ++ (V ++ [eU])).take s = U.tail := by
        have hl : U.tail.length = s := by simp [hUlen]
        rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
      have hJbounds : 2 ≤ (retSet φ m U.tail).card ∧ (retSet φ m U.tail).card ≤ p - 2 := by
        have := hBI_bounds _ hJrot; rwa [hJtake] at this
      have hne_R_gap : gapNonempty (lastGap (U.take s)) := by
        rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUc⟩
        · exact (hU_ne_nil h0).elim
        rw [List.concat_eq_append] at hUc
        have hI₀ : U.take s = I₀ := by
          have : I₀.length = s := by have := congrArg List.length hUc; simp at this; omega
          rw [hUc, List.take_left' this]
        rw [hUc, intervalGaps_append_singleton, ← hI₀, allGaps_eq_intervalGaps_append_lastGap] at hne
        exact (gapNonempty_append.mp hne).2
      have hBU_le : (retSet φ m U).card ≤ p - 2 := by
        have h1 : wt (retSet φ m U) = intervalWeight U := hrig
        have hpos : 1 ≤ (retSet φ m U).card := by
          rw [← hslide.1]
          exact card_pos.mpr ((card_pos.mp (by omega)).add (gapSum_nonempty hne_R_gap))
        unfold wt at h1; omega
      have hBU_ge2 : 2 ≤ (retSet φ m U).card := by
        have hle := card_add_ge_left (A := retSet φ m (U.take s)) (B := gapSum (lastGap (U.take s)))
          (gapSum_nonempty hne_R_gap)
        rw [hslide.1] at hle; omega
      let R := gapSum (lastGap (U.take s))
      let L := gapSum (U.head hU_ne_nil).2
      have hAP_U : IsAP (retSet φ m U) δ := by
        by_cases hR1 : R.card = 1
        · obtain ⟨r, hr⟩ := card_eq_one.mp hR1
          rw [← hslide.1]
          change IsAP (retSet φ m (U.take s) + R) δ
          rw [hr]
          exact isAP_add_singleton_right hAP_I
        · have hRne : R.Nonempty := gapSum_nonempty hne_R_gap
          have hR2 : 2 ≤ R.card := by have := card_pos.mpr hRne; omega
          have hRmin : (retSet φ m (U.take s) + R).card = (retSet φ m (U.take s)).card + R.card - 1 := by
            have h1 := hslide.1
            have h2 := hslide.2.2.1
            have h3 : wt R = gapWeight (lastGap (U.take s)) := hslide.2.2.2.2.1
            have h4 : wt (retSet φ m U) = intervalWeight U := hrig
            have hwt_sp : intervalWeight U = intervalWeight (U.take s) + gapWeight (lastGap (U.take s)) := by
              rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUc⟩
              · exact (hU_ne_nil h0).elim
              rw [List.concat_eq_append] at hUc
              have hI₀ : U.take s = I₀ := by
                have : I₀.length = s := by have := congrArg List.length hUc; simp at this; omega
                rw [hUc, List.take_left' this]
              conv_lhs => rw [hUc, intervalWeight, intervalGaps_append_singleton, ← hI₀,
                allGaps_eq_intervalGaps_append_lastGap, gapWeight_append]
              rfl
            rw [h1]; unfold wt at h2 h3 h4; omega
          obtain ⟨δ', hδ', hI', hR'⟩ := vosper hp_odd hIbounds.1 hR2 (by rw [hslide.1]; exact hBU_le) hRmin
          have hdd := ap_diff_unique hIbounds.1 hIbounds.2 hδ hδ' hAP_I hI'
          have hRδ : IsAP R δ := by
            rcases hdd with rfl | rfl
            · exact hR'
            · simpa only [neg_neg] using isAP_neg_diff hR'
          have hRsum_le : (retSet φ m (U.take s)).card + R.card - 1 ≤ p := by
            have := hRmin; rw [hslide.1] at this; omega
          rw [← hslide.1]
          exact isAP_add hδ (card_pos.mp (by omega)) hRne hAP_I hRδ hRsum_le
      have hAP_JL : IsAP (retSet φ m U.tail) δ ∧ IsAP L δ := by
        by_cases hL1 : L.card = 1
        · obtain ⟨l, hl⟩ := card_eq_one.mp hL1
          have hEqL : {l} + retSet φ m U.tail = retSet φ m U := by
            rw [← hl]; exact hslide.2.1
          exact ⟨isAP_of_add_singleton_left (hEqL.symm ▸ hAP_U), hl ▸ isAP_singleton l δ⟩
        · have hJne : U.tail ≠ [] := by
            intro h
            have hl : U.tail.length = s := by simp [hUlen]
            rw [h] at hl; simp at hl; omega
          have hLne : L.Nonempty := gapSum_nonempty (by
            have hhead' : (U.head hU_ne_nil).2 = eU.2 := by simp [hUcons]
            rw [hhead']
            rw [hUcons, intervalGaps_cons_of_ne_nil _ (by simp [hUcons] at hJne; exact hJne)] at hne
            exact (gapNonempty_append.mp hne).1)
          have hL2 : 2 ≤ L.card := by have := card_pos.mpr hLne; omega
          have hLmin : (L + retSet φ m U.tail).card = L.card + (retSet φ m U.tail).card - 1 := by
            have h1 := hslide.2.1
            have h2 := hslide.2.2.2.1
            have h3 : wt L = gapWeight (U.head hU_ne_nil).2 := hslide.2.2.2.2.2.1
            have h4 : wt (retSet φ m U) = intervalWeight U := hrig
            have hwt_sp : intervalWeight U = gapWeight (U.head hU_ne_nil).2 + intervalWeight U.tail := by
              have hhead' : (U.head hU_ne_nil).2 = eU.2 := by simp [hUcons]
              rw [hhead']
              conv_lhs => rw [hUcons]
              simp only [intervalWeight, intervalGaps_cons_of_ne_nil eU (by simp [hUcons] at hJne; exact hJne),
                gapWeight_append, hUcons, List.tail_cons]
            rw [h1]; unfold wt at h2 h3 h4; omega
          obtain ⟨δ'', hδ'', hL'', hJ''⟩ := vosper hp_odd hL2 hJbounds.1 (by rw [hslide.2.1]; exact hBU_le) hLmin
          have hLsum_le : L.card + (retSet φ m U.tail).card - 1 ≤ p := by
            have := hLmin; rw [hslide.2.1] at this; omega
          have hU'' : IsAP (retSet φ m U) δ'' := by
            rw [← hslide.2.1]
            exact isAP_add hδ'' hLne (card_pos.mp (by omega)) hL'' hJ'' hLsum_le
          have hdd := ap_diff_unique hBU_ge2 hBU_le hδ hδ'' hAP_U hU''
          rcases hdd with rfl | rfl
          · exact ⟨hJ'', hL''⟩
          · exact ⟨by simpa only [neg_neg] using isAP_neg_diff hJ'',
              by simpa only [neg_neg] using isAP_neg_diff hL''⟩
      exact ⟨hAP_U, hAP_JL.1, hAP_JL.2, hslide.2.2.2.2.2.1⟩
    -- Start slide from W₁ := U₀.tail ++ (V₀ ++ [e₀]) where B(W₁.take s) = B(U₀.tail) is AP(δ)!
    let W₁ := U₀.tail ++ (V₀ ++ [e₀])
    have hr₁ : W ~r W₁ := hJ₀rot
    have hAP_start : IsAP (retSet φ m (W₁.take s)) δ := by rwa [hJ₀take]
    have hAP_all_B : ∀ W', W ~r W' → IsAP (retSet φ m (W'.take s)) δ := by
      intro W' hr'
      exact OlsonCentral.slide (s := s) (f := retSet φ m) (P := fun S => IsAP S δ)
        (by rw [← hr₁.perm.length_eq]; omega : s < W₁.length) hAP_start
        (fun U V hrU hUlen hAPI => (hstep_ap U V (hr₁.trans hrU) hUlen hAPI).2.1)
        (hr₁.symm.trans hr')
    have hAP_all_gaps : ∀ e ∈ W,
        gapNonempty e.2 ∧ wt (gapSum e.2) = gapWeight e.2 ∧ IsAP (gapSum e.2) δ := by
      intro e he
      obtain ⟨p1, p2, hsp⟩ := List.append_of_mem he
      let We := e :: (p2 ++ p1)
      have hre : W ~r We := by
        rw [hsp]
        simpa only [We, List.cons_append, List.append_assoc] using
          (List.isRotated_append (l := p1) (l' := e :: p2))
      have hWelen : We.length = W.length := hre.perm.length_eq.symm
      let Ue := We.take (s + 1)
      let Ve := We.drop (s + 1)
      have hrUe : W ~r Ue ++ Ve := by simpa [Ue, Ve, List.take_append_drop] using hre
      have hUelen : Ue.length = s + 1 := by simp [Ue, hWelen]; omega
      have hAPI : IsAP (retSet φ m (Ue.take s)) δ := by
        have h1 := hAP_all_B We hre
        have h2 : Ue.take s = We.take s := by
          simp [Ue, List.take_take, Nat.min_eq_left (by omega : s ≤ s + 1)]
        rwa [h2]
      have hst := hstep_ap Ue Ve hrUe hUelen hAPI
      have hhead_e : (Ue.head (by intro h; simp [h] at hUelen)).2 = e.2 := by simp [Ue, We]
      have hne_e : gapNonempty e.2 := by
        have h1 := (nonemptyGaps_of_isRotated hre).mp hW.2.1
        rw [nonemptyGaps, allGaps_cons] at h1
        exact (gapNonempty_append.mp h1).1
      exact ⟨hne_e, hhead_e ▸ hst.2.2.2, hhead_e ▸ hst.2.2.1⟩
    -- Conclude every W'.take s is good via ap_eq_of_card_diff_mean!
    intro W' hr'
    let I := W'.take s
    have hW'len : W'.length = W.length := hr'.perm.length_eq.symm
    have hI_ap : IsAP (retSet φ m I) δ := hAP_all_B W' hr'
    have hI_bounds : 2 ≤ (retSet φ m I).card ∧ (retSet φ m I).card ≤ p - 2 := hBI_bounds W' hr'
    have hI_drop_mem : ∀ e ∈ I.dropLast, e ∈ W := by
      intro e he
      have h1 : e ∈ I := List.dropLast_subset I he
      have h2 : e ∈ W' := List.mem_of_mem_take h1
      exact hr'.perm.mem_iff.mpr h2
    have hI_wt_le : 1 + totalWeight I.dropLast ≤ p := by
      have h1 : totalWeight I.dropLast = intervalWeight I := rfl
      have h2 := intervalWeight_le_totalWeight_of_infix (I := I) (W := W') (List.take_prefix s W').isInfix
      rw [← totalWeight_of_isRotated hr'] at h2
      omega
    obtain ⟨hDI_ap, hDI_wt⟩ := isAP_allSum_of_all_AP hδ I.dropLast
      (fun e he => hAP_all_gaps e (hI_drop_mem e he)) hI_wt_le
    change IsAP (intervalSum I) δ at hDI_ap
    change wt (intervalSum I) = intervalWeight I at hDI_wt
    have hIne_gaps : gapNonempty (intervalGaps I) :=
      gapNonempty_interval_of_infix (List.take_prefix s W').isInfix ((nonemptyGaps_of_isRotated hr').mp hW.2.1)
    have hDI_ne : (intervalSum I).Nonempty := gapSum_nonempty hIne_gaps
    have hBI_wt : wt (retSet φ m I) = intervalWeight I := by
      let U := W'.take (s + 1)
      let V := W'.drop (s + 1)
      have hrU : W ~r U ++ V := by simpa [U, V, List.take_append_drop] using hr'
      have hUlen : U.length = s + 1 := by simp [U, hW'len]; omega
      obtain ⟨hrig, hne, hwt⟩ := hrig_step U V hrU hUlen
      have hslide := prime_slide hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hne hwt hrig
      have hIeq : U.take s = I := by
        simp [U, I, List.take_take, Nat.min_eq_left (by omega : s ≤ s + 1)]
      simpa [hIeq] using hslide.2.2.1
    have hcard_eq_DI : (intervalSum I).card = (retSet φ m I).card := by
      have h1 := card_pos.mpr hDI_ne
      unfold wt at hDI_wt hBI_wt; omega
    have hDI_lt : (intervalSum I).card < p := by omega
    have hmean_DI : mean (intervalSum I) = intervalMeans I :=
      mean_gapSum_of_minimal hp_odd hIne_gaps hDI_lt hDI_wt
    let X : Finset (ZMod p) := {c} + intervalSum I
    have hX_card : X.card = (intervalSum I).card := by
      have h1 : X = (intervalSum I).image (· + c) := by
        ext z; simp only [X, mem_add, mem_singleton, mem_image]
        constructor
        · rintro ⟨_, rfl, u, hu, rfl⟩; exact ⟨u, hu, add_comm _ _⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨c, rfl, u, hu, add_comm _ _⟩
      rw [h1, card_image_of_injective _ (add_left_injective c)]
    have hX_mean : mean X = mean (retSet φ m I) := by
      rw [mean_add_singleton hp_odd c hDI_ne hDI_lt, hmean_DI]
      have hval := hval_all W' hr'
      unfold val at hval
      linear_combination -hval
    have hX_eq : X = retSet φ m I :=
      ap_eq_of_card_diff_mean hp_odd hδ ((singleton_nonempty c).add hDI_ne)
        (by omega) (by omega) (isAP_add_singleton_left hDI_ap) hI_ap hX_mean
    intro x hx
    rw [← hX_eq]
    exact add_mem_add (mem_singleton_self c) hx

lemma fill_good {φ : ZMod p → G} (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    {m s : ℕ} (hs1 : 1 ≤ s) (c : ZMod p) :
    ∀ (k : ℕ) (V : List (Entry G p)), k * s ≤ V.length →
      (∀ I, I <:+: V → I.length = s → good φ m c I) →
      ∀ x ∈ allSum V, φ ((k : ZMod p) * c + x) ∈ fullProd φ (k * m) V := by
  intro k
  induction k with
  | zero =>
    intro V _ _ x hx
    simpa using fullProd_zero_of_mem_allSum φ hφ0 hφ_add V hx
  | succ k ih =>
    intro V hlen hgood x hx
    rw [Nat.succ_mul] at hlen
    let I := V.take s
    let R := V.drop s
    have hIlen : I.length = s := by simp [I]; omega
    have hIne : I ≠ [] := by intro h; rw [h] at hIlen; simp at hIlen; omega
    have hRlen : k * s ≤ R.length := by simp [R]; omega
    have hsplit : V = I ++ R := (List.take_append_drop s V).symm
    have hsum_split : allSum V = intervalSum I + gapSum (lastGap I) + allSum R := by
      rw [hsplit, allSum, allGaps_append, allGaps_eq_intervalGaps_append_lastGap I,
        gapSum_append, gapSum_append]
      rfl
    rw [hsum_split] at hx
    obtain ⟨ab, hab, xR, hxR, rfl⟩ := mem_add.mp hx
    obtain ⟨xI, hxI, xg, hxg, rfl⟩ := mem_add.mp hab
    have hgI : good φ m c I := hgood I (List.take_prefix s V).isInfix hIlen
    have hmemI : φ (c + xI) ∈ intProd φ m I := (mem_retSet φ m I _).mp (hgI xI hxI)
    have hfullI : φ (c + xI) * φ xg ∈ fullProd φ m I :=
      (fullProd_eq_intProd_mul_last φ hφ_add m hIne _).mpr ⟨φ (c + xI), hmemI, xg, hxg, rfl⟩
    have hfullR : φ ((k : ZMod p) * c + xR) ∈ fullProd φ (k * m) R :=
      ih R hRlen (fun J hJ => hgood J (hJ.trans (List.drop_suffix s V).isInfix)) xR hxR
    have hprod := fullProd_append φ hfullI hfullR
    rw [← hsplit, show m + k * m = (k + 1) * m by rw [Nat.succ_mul, add_comm]] at hprod
    have harg : ((k + 1 : ℕ) : ZMod p) * c + (xI + xg + xR) =
        (c + xI) + xg + ((k : ZMod p) * c + xR) := by push_cast; ring
    rw [harg, hφ_add, hφ_add]
    exact hprod

lemma off_cut_good {φ : ZMod p → G} {χ : G → ZMod p} {q m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) {W : List (Entry G p)} (hW : Admissible φ q m s W)
    (hflat_cut : ∀ U V, W ~r U ++ V → V <:+: W → ¬ Flexible φ m s U)
    {c : ZMod p} {Z : List (Entry G p)} (hZ : W ~r Z) (hgoodZ : good φ m c (Z.take s)) :
    ∃ I, I <:+: W ∧ I.length = s ∧ good φ m c I := by
  obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
  have hlen : s < W.length := by
    have h1 := hW.1
    have h2 : 2 * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ hq2
    omega
  obtain ⟨A, B, hAB, rfl⟩ := OlsonCentral.cut hZ
  clear hZ
  induction B generalizing A with
  | nil =>
    simp only [List.append_nil, List.nil_append] at hAB hgoodZ
    subst A
    exact ⟨W.take s, (List.take_prefix s W).isInfix, by simp [hlen.le], hgoodZ⟩
  | cons x B ih =>
    by_cases h : s ≤ B.length + 1
    · have h' : s ≤ (x :: B).length := h
      rw [List.take_append_of_le_length h'] at hgoodZ
      exact ⟨(x :: B).take s, (List.take_prefix s _).isInfix.trans (hAB ▸ List.infix_append_right),
        by rw [List.length_take, Nat.min_eq_left h'], hgoodZ⟩
    have hle : s ≤ (B ++ A).length := by
      rw [hAB, List.length_append, List.length_cons] at hlen
      rw [List.length_append]; omega
    let U := x :: (B ++ A).take s
    let V := (B ++ A).drop s
    have hV_in : V <:+: W := by
      rw [hAB]
      have hV' : V = A.drop (s - B.length) := by
        simp only [V, List.drop_append, List.drop_eq_nil_of_le (by omega : B.length ≤ s),
          List.nil_append]
      rw [hV']
      exact (List.drop_suffix _ _).isInfix.trans List.infix_append_left
    have hrUV : W ~r U ++ V := by
      rw [hAB]
      simpa only [U, V, List.cons_append, List.take_append_drop] using
        (List.isRotated_append (l := A) (l' := x :: B))
    have hUlen : U.length = s + 1 := by
      rw [List.length_append] at hle; simp [U, hle]
    have hrig : rigid φ m U :=
      Classical.byContradiction fun hnr => hflat_cut U V hrUV hV_in ⟨hUlen, hnr⟩
    have hUne : gapNonempty (intervalGaps U) :=
      gapNonempty_interval_of_infix List.infix_append_left ((nonemptyGaps_of_isRotated hrUV).mp hW.2.1)
    have hUwt : intervalWeight U ≤ p - 2 := by
      have h1 := intervalWeight_le_totalWeight_of_infix (I := U) (W := U ++ V) List.infix_append_left
      rw [← totalWeight_of_isRotated hrUV] at h1
      omega
    have hUtake : U.take s = (x :: B ++ A).take s := by
      dsimp only [U]
      rw [← List.take_succ_cons, List.take_take, Nat.min_eq_left (by omega), List.cons_append]
    have hgoodU : good φ m c (U.take s) := by rwa [hUtake]
    have hgood_tail : good φ m c ((B ++ A).take s) :=
      (good_iff_of_rigid hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hUlen hUne hUwt hrig).mp hgoodU
    have hAB' : W = (A ++ [x]) ++ B := by simp [hAB]
    have hgood_next : good φ m c ((B ++ (A ++ [x])).take s) := by
      rwa [← List.append_assoc, List.take_append_of_le_length hle]
    exact ih (A ++ [x]) hAB' hgood_next

/-- Lemma 2.4 (Existence of an off-cut good interval and realization of `q * c(W) + D(W)`). -/
lemma prime_realization {φ : ZMod p → G} {χ : G → ZMod p} {m s : ℕ}
    (hp_odd : 2 < p)
    (hφ0 : φ 0 = 1) (hφ_add : ∀ a b, φ (a + b) = φ a * φ b)
    (hφ_surj : ∀ x ∈ K, ∃ a, φ a = x)
    (hχ_ne : ∀ g, χ g ≠ 0) (hχ_conj : ∀ g a, g * φ a = φ (χ g * a) * g)
    (hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K)
    (hs1 : 1 ≤ s) :
    ∀ (q : ℕ) (W : List (Entry G p)), Admissible φ q m s W →
      (∃ I, I <:+: W ∧ I.length = s ∧ good φ m (termVal φ m s W) I) ∧
      (∀ x ∈ allSum W, (q : ZMod p) * termVal φ m s W + x ∈ circleTargets φ q m W) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro W hW
    obtain ⟨htw, hq2⟩ := totalWeight_le_of_admissible hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hW
    have hconf := prime_confluence hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 q W hW
    let c := termVal φ m s W
    have h2d : 2 * (s + 1) ≤ q * (s + 1) := Nat.mul_le_mul_right _ hq2
    have hWlen := hW.1
    by_cases hex_flex : ∃ U V, W ~r U ++ V ∧ Flexible φ m s U
    · -- Part (i): find an off-cut good interval
      have hpart1 : ∃ I, I <:+: W ∧ I.length = s ∧ good φ m c I := by
        by_cases hcross : ∃ U V, W ~r U ++ V ∧ Flexible φ m s U ∧ V <:+: W
        · obtain ⟨U, V, hrU, hfU, hVW⟩ := hcross
          obtain ⟨hq3, hadm'⟩ := admissible_removeArc hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hrU hfU
          obtain ⟨I', hI'in, hI'len, hI'good⟩ := (ih (q - 1) (by omega) _ hadm').1
          obtain ⟨I, hIV, hIeq⟩ := exists_infix_intEq_of_addTrailingGap ([retSet φ m U] ++ lastGap U) hI'in
          have hc_eq : termVal φ m s (removeArc φ m U V) = c := (hconf.1 U V hrU hfU _ (.refl _)).symm
          rw [hc_eq] at hI'good
          exact ⟨I, hIV.trans hVW, by rw [← intEq_length hIeq]; exact hI'len,
            (good_iff_of_intEq φ m c hIeq).mp hI'good⟩
        · have hflat_cut : ∀ U V, W ~r U ++ V → V <:+: W → ¬ Flexible φ m s U :=
            fun U V hrU hVW hfU => hcross ⟨U, V, hrU, hfU, hVW⟩
          obtain ⟨U, V, hrU, hfU⟩ := hex_flex
          obtain ⟨hq3, hadm'⟩ := admissible_removeArc hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hrU hfU
          obtain ⟨I', hI'in, hI'len, hI'good⟩ := (ih (q - 1) (by omega) _ hadm').1
          obtain ⟨I, ⟨a, b, hVeq⟩, hIeq⟩ :=
            exists_infix_intEq_of_addTrailingGap ([retSet φ m U] ++ lastGap U) hI'in
          have hc_eq : termVal φ m s (removeArc φ m U V) = c := (hconf.1 U V hrU hfU _ (.refl _)).symm
          rw [hc_eq] at hI'good
          have hIgood : good φ m c I := (good_iff_of_intEq φ m c hIeq).mp hI'good
          have hIlen : I.length = s := by rw [← intEq_length hIeq]; exact hI'len
          have hZrot : W ~r I ++ (b ++ U ++ a) := by
            apply hrU.trans
            rw [← hVeq]
            simpa only [List.append_assoc] using (List.isRotated_append (l := U ++ a) (l' := I ++ b))
          have hZgood : good φ m c ((I ++ (b ++ U ++ a)).take s) := by
            rwa [List.take_append_of_le_length (by omega), ← hIlen, List.take_length]
          exact off_cut_good hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hflat_cut hZrot hZgood
      -- Part (ii): slide from a good interval to a flexible U with good prefix
      refine ⟨hpart1, ?_⟩
      have hex_good_flex : ∃ U V, W ~r U ++ V ∧ Flexible φ m s U ∧ good φ m c (U.take s) := by
        by_contra hno
        obtain ⟨I, ⟨l, r, hWeq⟩, hIlen, hIgood⟩ := hpart1
        let Z := I ++ (r ++ l)
        have hrZ : W ~r Z := by
          rw [← hWeq]
          simpa only [Z, List.append_assoc] using (List.isRotated_append (l := l) (l' := I ++ r))
        have hstart : good φ m c (Z.take s) := by
          simp only [Z]
          rwa [List.take_append_of_le_length (by omega), ← hIlen, List.take_length]
        have hall_good : ∀ Z', Z ~r Z' → good φ m c (Z'.take s) := by
          intro Z' hrZ'
          exact OlsonCentral.slide (s := s) (f := id) (P := good φ m c)
            (by rw [← hrZ.perm.length_eq]; omega : s < Z.length) hstart
            (fun U V hrU hUlen hgU => by
              have hrig : rigid φ m U := Classical.byContradiction fun hnr =>
                hno ⟨U, V, hrZ.trans hrU, ⟨hUlen, hnr⟩, hgU⟩
              have hUne : gapNonempty (intervalGaps U) :=
                gapNonempty_interval_of_infix List.infix_append_left
                  ((nonemptyGaps_of_isRotated (hrZ.trans hrU)).mp hW.2.1)
              have hUwt : intervalWeight U ≤ p - 2 := by
                have h1 := intervalWeight_le_totalWeight_of_infix (I := U) (W := U ++ V)
                  List.infix_append_left
                rw [← totalWeight_of_isRotated (hrZ.trans hrU)] at h1; omega
              exact (good_iff_of_rigid hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1
                hUlen hUne hUwt hrig).mp hgU)
            hrZ'
        obtain ⟨U, V, hrU, hfU⟩ := hex_flex
        have hgU := hall_good (U ++ V) (hrZ.symm.trans hrU)
        rw [List.take_append_of_le_length (by rw [hfU.1]; omega)] at hgU
        exact hno ⟨U, V, hrU, hfU, hgU⟩
      obtain ⟨U, V, hrU, hfU, hgood_pre⟩ := hex_good_flex
      obtain ⟨hq3, hadm'⟩ := admissible_removeArc hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hrU hfU
      have hc_eq : termVal φ m s (removeArc φ m U V) = c := (hconf.1 U V hrU hfU _ (.refl _)).symm
      have hUne : U ≠ [] := by intro h; have := hfU.1; simp [h] at this
      have hVne : V ≠ [] := by
        intro h
        have h1 := hadm'.1; rw [removeArc, addTrailingGap_length, h] at h1; simp at h1
        have h2 : 2 * (s + 1) ≤ (q - 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hDU_sub : ∀ y ∈ intervalSum U, c + y ∈ retSet φ m U := by
        rcases U.eq_nil_or_concat with h0 | ⟨I₀, e_last, hUc⟩
        · exact (hUne h0).elim
        rw [List.concat_eq_append] at hUc
        have hI₀len : I₀.length = s := by
          have := congrArg List.length hUc; simp [hfU.1] at this; omega
        have hI₀ne : I₀ ≠ [] := by intro h; rw [h] at hI₀len; simp at hI₀len; omega
        have hI₀eq : U.take s = I₀ := by rw [hUc, List.take_left' hI₀len]
        have hDU_eq : intervalSum U = intervalSum I₀ + gapSum (lastGap I₀) := by
          rw [hUc, intervalSum, intervalGaps_append_singleton, allGaps_eq_intervalGaps_append_lastGap,
            gapSum_append]
          rfl
        intro y hy
        rw [hDU_eq] at hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_add.mp hy
        have h1 : c + y₁ ∈ retSet φ m I₀ := by rw [← hI₀eq]; exact hgood_pre y₁ (by rwa [hI₀eq])
        have hsub : retSet φ m I₀ + gapSum (lastGap I₀) ⊆ retSet φ m U := by
          rw [hUc]; exact retSet_add_right_subset hφ_add m hI₀ne e_last
        have : c + (y₁ + y₂) = (c + y₁) + y₂ := by ring
        rw [this]
        exact hsub (add_mem_add h1 hy₂)
      intro x hx
      have hx_rot : x ∈ allSum (U ++ V) := by rwa [← allSum_of_isRotated hrU]
      have hsum_UV : allSum (U ++ V) = intervalSum U + (gapSum (lastGap U) + allSum V) := by
        simp only [allSum, allGaps_append, allGaps_eq_intervalGaps_append_lastGap U,
          gapSum_append, intervalSum, add_assoc]
      rw [hsum_UV] at hx_rot
      obtain ⟨yU, hyU, yOut, hyOut, rfl⟩ := mem_add.mp hx_rot
      have hy'_mem : (c + yU) + yOut ∈ allSum (removeArc φ m U V) := by
        have hall_rem : allSum (removeArc φ m U V) =
            retSet φ m U + (gapSum (lastGap U) + allSum V) := by
          have h1 : allGaps (removeArc φ m U V) = allGaps V ++ [retSet φ m U] ++ lastGap U := by
            simp [removeArc, allGaps_addTrailingGap _ hVne, List.append_assoc]
          rw [allSum, h1, gapSum_append, gapSum_append, gapSum_singleton]
          simp only [allSum]
          rw [add_comm (gapSum (allGaps V)), add_assoc, add_comm (gapSum (allGaps V))]
        rw [hall_rem]
        exact add_mem_add (hDU_sub yU hyU) hyOut
      have hrec := (ih (q - 1) (by omega) _ hadm').2 _ hy'_mem
      rw [hc_eq] at hrec
      have harg : ((q - 1 : ℕ) : ZMod p) * c + (c + yU + yOut) = (q : ZMod p) * c + (yU + yOut) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
      rw [harg] at hrec
      exact circleTargets_removeArc_subset hφ_add (by omega) hrU hUne hVne hrec
    · -- No flexible interval: Lemma 2.3 gives every s-letter interval is good!
      have hstop : ∀ U V, W ~r U ++ V → ¬ Flexible φ m s U := fun U V hr hf => hex_flex ⟨U, V, hr, hf⟩
      have hall_good_rot := prime_rigid hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 hW hstop
      have hgood_inf : ∀ I, I <:+: W → I.length = s → good φ m c I := by
        rintro I ⟨l, r, hWeq⟩ hIlen
        have hrI : W ~r I ++ (r ++ l) := by
          rw [← hWeq]
          simpa only [List.append_assoc] using (List.isRotated_append (l := l) (l' := I ++ r))
        have hg := hall_good_rot (I ++ (r ++ l)) hrI
        have htake : (I ++ (r ++ l)).take s = I := by
          rw [List.take_append_of_le_length (by omega), ← hIlen, List.take_length]
        rwa [htake] at hg
      refine ⟨⟨W.take s, (List.take_prefix s W).isInfix, by simp [hWlen]; omega,
        hall_good_rot W (.refl W)⟩, ?_⟩
      intro x hx
      have hqs : q * s ≤ W.length := by
        rw [hWlen]
        have : q * (s + 1) = q * s + q := by ring
        omega
      have hmem := fill_good hφ0 hφ_add hs1 c q W hqs hgood_inf x hx
      rw [mem_circleTargets]
      exact ⟨W, .refl W, hmem⟩

lemma fullProd_nil_gaps_sublist {φ : ZMod p → G} (hφ0 : φ 0 = 1) :
    ∀ (W : List (Entry G p)) (k : ℕ) (x : G),
      (∀ e ∈ W, e.2 = []) → x ∈ fullProd φ k W →
      ∃ t, List.Sublist t (W.map Prod.fst) ∧ t.length = k ∧ t.prod = x := by
  intro W
  induction W with
  | nil =>
    intro k x _ hx
    simp only [fullProd] at hx
    split_ifs at hx with hk0
    · subst hk0; simp only [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨[], List.nil_sublist _, rfl, rfl⟩
    · exact hx.elim
  | cons e rest ih =>
    intro k x hnil hx
    rcases e with ⟨g, L⟩
    have hL : L = [] := hnil (g, L) (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ rest, e'.2 = [] := fun e' he' => hnil e' (List.mem_cons_of_mem _ he')
    subst hL
    obtain ⟨s, hs, ⟨y, hy, rfl⟩ | ⟨k', rfl, y, hy, rfl⟩⟩ := hx
    · have hs0 : s = 0 := mem_singleton.mp hs
      subst hs0
      obtain ⟨t, ht, htl, htp⟩ := ih k y hrest hy
      exact ⟨t, ht.trans (List.sublist_cons_self _ _), htl, by rw [hφ0, one_mul, htp]⟩
    · have hs0 : s = 0 := mem_singleton.mp hs
      subst hs0
      obtain ⟨t, ht, htl, htp⟩ := ih k' y hrest hy
      exact ⟨g :: t, List.Sublist.cons_cons g ht, by simp [htl], by simp [hφ0, htp]⟩

end CircleTheory

end OlsonPrime

theorem OMA.solution : OMA.R_opg_olsons_conjecture_R2.H1 := by
  intro G _ _ K _ _ hp hp_odd hq w hlen
  classical
  let p := Nat.card K
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic K := isCyclic_of_prime_card (p := p) rfl
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := K)
  have hz_top : Subgroup.zpowers z = ⊤ := by
    ext x; simp [hz x]
  have hz_ordK : orderOf z = p := by
    have h1 : Nat.card (Subgroup.zpowers z) = orderOf z := by rw [Nat.card_zpowers]
    rw [hz_top] at h1
    have h2 : Nat.card (⊤ : Subgroup K) = p := Nat.card_congr Subgroup.topEquiv.toEquiv
    exact h1.symm.trans h2
  have hz_ordG : orderOf (z : G) = p :=
    (orderOf_submonoid (H := K.toSubmonoid) z).trans hz_ordK
  have hz_pow_p : (z : G) ^ p = 1 := by rw [← hz_ordG, pow_orderOf_eq_one]
  let φ : ZMod p → G := fun a => (z : G) ^ a.val
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ_add : ∀ a b : ZMod p, φ (a + b) = φ a * φ b := by
    intro a b
    dsimp only [φ]
    rw [ZMod.val_add, ← pow_add]
    have hmod : (a.val + b.val) % p = (a.val + b.val) % orderOf (z : G) := by rw [hz_ordG]
    rw [hmod, pow_mod_orderOf]
  have hφ_mem : ∀ a : ZMod p, φ a ∈ K := fun a => K.pow_mem z.property a.val
  have hφ_inj : Function.Injective φ := by
    intro a b h
    have ha : a.val < orderOf (z : G) := by rw [hz_ordG]; exact ZMod.val_lt a
    have hb : b.val < orderOf (z : G) := by rw [hz_ordG]; exact ZMod.val_lt b
    exact ZMod.val_injective p (pow_injOn_Iio_orderOf ha hb h)
  have hφ_surj : ∀ x ∈ K, ∃ a : ZMod p, φ a = x := by
    intro x hx
    obtain ⟨k, hk⟩ := hz ⟨x, hx⟩
    have hkx : (z : G) ^ k = x := by
      have := congrArg Subtype.val hk
      simpa using this
    let a : ZMod p := (k : ZMod p)
    refine ⟨a, ?_⟩
    have heq_z : (a.val : ℤ) % (p : ℤ) = k % (p : ℤ) := by
      have h1 : ((a.val : ℤ) : ZMod p) = (k : ZMod p) := by
        simp [a]
      exact (ZMod.intCast_eq_intCast_iff _ _ p).mp h1
    have heq_ord : (a.val : ℤ) % (orderOf (z : G) : ℤ) = k % (orderOf (z : G) : ℤ) := by
      rw [hz_ordG]; exact heq_z
    dsimp only [φ]
    rw [← zpow_natCast, ← zpow_mod_orderOf, heq_ord, zpow_mod_orderOf, hkx]
  have hconj_ex : ∀ g : G, ∃ c : ZMod p, φ c = g * (z : G) * g⁻¹ :=
    fun g => hφ_surj _ (‹K.Normal›.conj_mem _ z.property g)
  choose χ hχ using hconj_ex
  have hχ_ne : ∀ g : G, χ g ≠ 0 := by
    intro g h0
    have h1 := hχ g
    rw [h0, hφ0] at h1
    have hz1 : (z : G) = 1 := by
      apply mul_left_cancel (a := g)
      apply mul_right_cancel (b := g⁻¹)
      simpa using h1.symm
    rw [hz1, orderOf_one] at hz_ordG
    have := hp.two_le
    omega
  have hχ_conj : ∀ g : G, ∀ a : ZMod p, g * φ a = φ (χ g * a) * g := by
    intro g a
    have hnat : ∀ n : ℕ, g * φ (n : ZMod p) = φ (χ g * (n : ZMod p)) * g := by
      intro n
      induction n with
      | zero => simp [hφ0]
      | succ n ih =>
        have hφ1 : φ 1 = (z : G) := by
          dsimp only [φ]
          have : (1 : ZMod p).val = 1 := ZMod.val_one p
          rw [this, pow_one]
        have hstep1 : g * (z : G) = φ (χ g) * g := by
          have := hχ g
          exact mul_inv_eq_iff_eq_mul.mp this.symm
        push_cast
        rw [hφ_add, ← mul_assoc, ih, mul_assoc, hφ1, hstep1, ← mul_assoc, ← hφ_add]
        congr 2; ring
    simpa [ZMod.natCast_zmod_val] using hnat a.val
  let m := Nat.card (G ⧸ K)
  have hm_pos : 0 < m := Nat.card_pos
  let s := 2 * m - 1
  have hs1 : 1 ≤ s := by omega
  have hcardG : Nat.card G = p * m := by
    rw [K.card_eq_card_quotient_mul_card_subgroup, mul_comm]
  have hwin : ∀ x : List G, x.length = s → ∃ t, List.Sublist t x ∧ t.length = m ∧ t.prod ∈ K := by
    intro x hx
    let π := QuotientGroup.mk' K
    have he : (x.map π).length + 1 = 2 * m := by rw [List.length_map, hx]; omega
    obtain ⟨y, hy, ly, ey⟩ := hq _ he
    obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hy
    rw [List.length_map] at ly
    refine ⟨t, ht, ly, (QuotientGroup.eq_one_iff _).mp ?_⟩
    change π t.prod = 1
    rwa [map_list_prod]
  by_contra hnone
  let W : List (OlsonPrime.Entry G p) := w.map fun g => (g, [])
  have hW_len : W.length = p * (s + 1) - 1 := by
    have h1 : s + 1 = 2 * m := by omega
    rw [List.length_map, h1]
    have h2 : w.length + 1 = 2 * (p * m) := by rwa [hcardG] at hlen
    have h3 : p * (2 * m) = 2 * (p * m) := by ring
    omega
  have hW_ne : OlsonPrime.nonemptyGaps W := by
    intro A hA
    simp only [OlsonPrime.allGaps, W, List.map_map, Function.comp_def, List.mem_flatten,
      List.mem_map] at hA
    obtain ⟨L, ⟨_, _, rfl⟩, hAL⟩ := hA
    simp at hAL
  have hW_not0 : (0 : ZMod p) ∉ OlsonPrime.circleTargets φ p m W := by
    intro h0
    rw [OlsonPrime.mem_circleTargets] at h0
    obtain ⟨W', hrW', hmem⟩ := h0
    have hnil' : ∀ e ∈ W', e.2 = [] := by
      intro e he
      have heW : e ∈ W := hrW'.perm.mem_iff.mpr he
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp heW
      rfl
    obtain ⟨t', ht', ht'len, ht'prod⟩ := OlsonPrime.fullProd_nil_gaps_sublist hφ0 W' (p * m) (φ 0) hnil' hmem
    rw [hφ0] at ht'prod
    have hrot_fst : W'.map Prod.fst ~r w := by
      have h1 : W.map Prod.fst = w := by simp [W, Function.comp_def]
      rw [← h1]
      exact (hrW'.symm.map Prod.fst)
    obtain ⟨t, ht, htlen, htprod⟩ := OlsonCentral.rotate_return (Subgroup.one_mem _) hrot_fst
      ⟨t', ht', ht'len, ht'prod⟩
    exact hnone ⟨t, ht, hcardG.symm ▸ htlen, htprod⟩
  have hW_adm : OlsonPrime.Admissible φ p m s W :=
    ⟨hW_len, hW_ne, hW_not0, by simp⟩
  have hreal := (OlsonPrime.prime_realization hp_odd hφ0 hφ_add hφ_surj hχ_ne hχ_conj hwin hs1 p W hW_adm).2
  have h0sum : (0 : ZMod p) ∈ OlsonPrime.allSum W := by
    have hW_all : OlsonPrime.allGaps W = [] := by
      simp only [OlsonPrime.allGaps, W, List.map_map, Function.comp_def]
      induction w with
      | nil => rfl
      | cons g rest _ => simp
    simp [OlsonPrime.allSum, hW_all, OlsonPrime.gapSum]
  have h0in := hreal 0 h0sum
  rw [ZMod.natCast_self, zero_mul, add_zero] at h0in
  exact hW_not0 h0in

