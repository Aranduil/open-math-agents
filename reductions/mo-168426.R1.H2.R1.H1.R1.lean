import OMAReductions.R_mo_168426_R1_H2_R1

/-!
Regime reduction and unconditional bounds for reflection-invariant cubic cuts

This file reduces `OMA.R_mo_168426_R1_H2_R1.H1` (Cheeger expansion for
reflection-invariant subsets under `x ↦ x + 1` and `x ↦ x ^ 3` over `ZMod p`,
`p % 3 = 2`) by proving unconditionally:

1. Exact equivalence with reflection-invariant subsets `A : Finset (ZMod p)`
   satisfying `2 * A.card ≤ p`, and all small primes `p < 10 ^ 20` or small
   sets `A.card ≤ 10 ^ 10` via connectedness of translation.
2. Any subset contained in the short symmetric window `[-100 √p, 100 √p]`
   (regardless of additive boundary size), via a first-difference quadratic
   bucketing bound combined with a non-wrapping cubic-run lemma.
3. The complete quadratic Gauss sum norm `‖∑ x, e_p (a x^2 + b x)‖^2 = p`,
   a Van der Corput cubic exponential sum bound in terms of `E_add`, and the
   resulting Fourier expansion bound killing all cuts with
   `64 * E_add^2 * (1 + log p)^2 * √p ≤ A.card`.
4. All single cyclic symmetric intervals `E_add = 1` of every size
   `1 ≤ A.card ≤ p / 2` (whether containing `0` or not), combining the
   short-window bounds, a Fejér-kernel majorant for `200 √p ≤ A.card ≤ p / 100`,
   and the Fourier low-boundary bound for `p / 100 ≤ A.card`.

The remaining cuts partition cleanly into three mutually disjoint regimes:
sparse (`H1`), intermediate with large additive boundary (`H2`), and dense
with large additive boundary (`H3`).
-/

namespace OMA.R_mo_168426_R1_H2_R1_H1_R1
open Finset

/-- Sparse symmetric cuts: `10^10 < |A| ≤ √p`, at least two cyclic runs,
and not contained in `[-100 √p, 100 √p]`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 → 10 ^ 20 ≤ p →
    ∀ A : Finset (ZMod p), (∀ x, -x ∈ A ↔ x ∈ A) →
      10 ^ 10 < A.card → A.card ^ 2 ≤ p →
      2 ≤ ((A.image (· + 1)) \ A).card →
      (∃ x ∈ A, 100 * Nat.sqrt p < min x.val (-x).val) →
      (A.card : ℝ) ≤ C * ((((A.image (· + 1)) \ A).card : ℝ) +
        (((A.image (· ^ 3)) \ A).card : ℝ))

/-- Intermediate symmetric cuts: `√p < |A| < p / 16`, at least two cyclic runs,
and large additive boundary `|A| < 64 E_add^2 (1 + log p)^2 √p`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 → 10 ^ 20 ≤ p →
    ∀ A : Finset (ZMod p), (∀ x, -x ∈ A ↔ x ∈ A) →
      p < A.card ^ 2 → 16 * A.card < p →
      2 ≤ ((A.image (· + 1)) \ A).card →
      (A.card : ℝ) < 64 * (((A.image (· + 1)) \ A).card : ℝ) ^ 2 *
        (1 + Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) →
      (A.card : ℝ) ≤ C * ((((A.image (· + 1)) \ A).card : ℝ) +
        (((A.image (· ^ 3)) \ A).card : ℝ))

/-- Dense symmetric cuts: `p / 16 ≤ |A| ≤ p / 2`, at least two cyclic runs,
and large additive boundary `|A| < 64 E_add^2 (1 + log p)^2 √p`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 → 10 ^ 20 ≤ p →
    ∀ A : Finset (ZMod p), (∀ x, -x ∈ A ↔ x ∈ A) →
      p ≤ 16 * A.card → 2 * A.card ≤ p →
      2 ≤ ((A.image (· + 1)) \ A).card →
      (A.card : ℝ) < 64 * (((A.image (· + 1)) \ A).card : ℝ) ^ 2 *
        (1 + Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) →
      (A.card : ℝ) ≤ C * ((((A.image (· + 1)) \ A).card : ℝ) +
        (((A.image (· ^ 3)) \ A).card : ℝ))

section Helpers

/-! Part 1: Edge identities, complement symmetry, and connectedness -/

private lemma zmod_eq_zero_of_val {p : ℕ} [Fact p.Prime] {x : ZMod p} (h : x.val = 0) : x = 0 := by
  rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]

private lemma sdiff_image_card_comm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (T : α → α) (hT : Function.Bijective T) :
    ((A.image T) \ A).card = (A \ (A.image T)).card := by
  have hcard : (A.image T).card = A.card := card_image_of_injective A hT.injective
  have h1 := card_sdiff_add_card_inter (A.image T) A
  have h2 := card_sdiff_add_card_inter A (A.image T)
  rw [inter_comm] at h2
  omega

private lemma card_sdiff_image_add_filter {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (T : α → α) (hT : Function.Bijective T) :
    ((A.image T) \ A).card + (A.filter (fun x => T x ∈ A)).card = A.card := by
  have h1 : ((A.image T) \ A).card = (A.filter (fun x => T x ∉ A)).card := by
    refine card_bij (fun y _ => Function.surjInv hT.surjective y) ?_ ?_ ?_
    · intro y hy
      simp only [mem_sdiff, mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy.1
      have hinv : Function.surjInv hT.surjective (T x) = x :=
        hT.injective (Function.surjInv_eq hT.surjective (T x))
      simp [hinv, hx, hy.2]
    · intro y1 _ y2 _ heq
      have := congrArg T heq
      simpa [Function.surjInv_eq hT.surjective] using this
    · intro x hx
      simp only [mem_filter] at hx
      refine ⟨T x, mem_sdiff.mpr ⟨mem_image_of_mem T hx.1, hx.2⟩, ?_⟩
      exact hT.injective (Function.surjInv_eq hT.surjective (T x))
  rw [h1]
  exact card_filter_add_card_filter_not (s := A) (p := fun x => T x ∈ A) |> fun h => by omega

private lemma sdiff_image_compl_card {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (T : α → α) (hT : Function.Bijective T) :
    ((Aᶜ.image T) \ Aᶜ).card = ((A.image T) \ A).card := by
  have h_eq : (Aᶜ.image T) \ Aᶜ = A \ (A.image T) := by
    ext y
    obtain ⟨x, rfl⟩ := hT.surjective y
    simp only [mem_sdiff, mem_image, mem_compl]
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hAx⟩
      have hxz : z = x := hT.injective hzx
      subst hxz
      exact ⟨not_not.mp hAx, fun ⟨w, hw, hwx⟩ => hz (hT.injective hwx ▸ hw)⟩
    · rintro ⟨hAx, hni⟩
      exact ⟨⟨x, fun hx => hni ⟨x, hx, rfl⟩, rfl⟩, not_not.mpr hAx⟩
  rw [h_eq, ← sdiff_image_card_comm A T hT]

private lemma ind_energy_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (T : α → α) (hT : Function.Bijective T) :
    (∑ x : α, ((if T x ∈ A then (1 : ℝ) else 0) - (if x ∈ A then 1 else 0)) ^ 2) =
      2 * (((A.image T) \ A).card : ℝ) := by
  let e := Equiv.ofBijective T hT
  have hterm (x : α) :
      ((if T x ∈ A then (1 : ℝ) else 0) - (if x ∈ A then 1 else 0)) ^ 2 =
        (if T x ∈ A ∧ x ∉ A then (1 : ℝ) else 0) +
          (if T x ∉ A ∧ x ∈ A then (1 : ℝ) else 0) := by
    by_cases h1 : T x ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
  simp_rw [hterm, sum_add_distrib, sum_boole]
  have hc1 : (univ.filter (fun x => T x ∈ A ∧ x ∉ A)).card = (A \ (A.image T)).card := by
    refine card_bij (fun x _ => T x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [mem_sdiff, mem_image, not_exists, not_and]
      exact ⟨hx.1, fun z hz hzx => hx.2 (hT.injective hzx ▸ hz)⟩
    · intro x _ y _ hxy
      exact hT.injective hxy
    · intro y hy
      simp only [mem_sdiff, mem_image, not_exists, not_and] at hy
      obtain ⟨x, rfl⟩ := hT.surjective y
      refine ⟨x, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hy.1, fun hx => hy.2 x hx rfl⟩
  have hc2 : (univ.filter (fun x => T x ∉ A ∧ x ∈ A)).card = ((A.image T) \ A).card := by
    refine card_bij (fun x _ => T x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem T hx.2, hx.1⟩
    · intro x _ y _ hxy
      exact hT.injective hxy
    · intro y hy
      simp only [mem_sdiff, mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy.1
      exact ⟨x, by simp [hy.2, hx], rfl⟩
  rw [hc1, hc2, ← sdiff_image_card_comm A T hT]
  ring

private lemma add_edge_pos {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h1 : A.Nonempty) (h2 : A ≠ univ) :
    1 ≤ ((A.image (· + 1)) \ A).card := by
  by_contra hlt
  have hempty : (A.image (· + 1)) \ A = ∅ := card_eq_zero.mp (by omega)
  have hclosed : ∀ x, x ∈ A → x + 1 ∈ A := by
    intro x hx
    by_contra hnx
    have : x + 1 ∈ (A.image (· + 1)) \ A :=
      mem_sdiff.mpr ⟨mem_image_of_mem (· + 1) hx, hnx⟩
    rw [hempty] at this
    exact notMem_empty _ this
  obtain ⟨a, ha⟩ := h1
  have hall_nat : ∀ k : ℕ, a + (k : ZMod p) ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := hclosed (a + (k : ZMod p)) ih
      simpa [Nat.cast_succ, add_assoc] using this
  apply h2
  ext y
  simp only [mem_univ, iff_true]
  have := hall_nat (y - a).val
  simpa using this

private lemma card_sdiff_add_inv {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (A.filter (fun x => x - 1 ∉ A)).card = ((A.image (· + 1)) \ A).card := by
  rw [sdiff_image_card_comm A (· + 1) (Equiv.addRight (1 : ZMod p)).bijective]
  congr 1
  ext x
  simp only [mem_filter, mem_sdiff, mem_image, not_exists, not_and]
  constructor
  · rintro ⟨hx, hnx⟩
    exact ⟨hx, fun y hy hyx => hnx (by rwa [show x - 1 = y by linear_combination -hyx])⟩
  · rintro ⟨hx, hni⟩
    exact ⟨hx, fun h => hni (x - 1) h (sub_add_cancel x 1)⟩

private lemma card_shift_symmDiff_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h : ℕ) :
    (univ.filter (fun x : ZMod p =>
      (x + (h : ZMod p) ∈ A) ≠ (x ∈ A))).card ≤ 2 * h * ((A.image (· + 1)) \ A).card := by
  have h1_bound : (univ.filter (fun x : ZMod p => (x + 1 ∈ A) ≠ (x ∈ A))).card ≤
      2 * ((A.image (· + 1)) \ A).card := by
    let S1 := univ.filter (fun x : ZMod p => x + 1 ∈ A ∧ x ∉ A)
    let S2 := univ.filter (fun x : ZMod p => x + 1 ∉ A ∧ x ∈ A)
    have hsub : univ.filter (fun x : ZMod p => (x + 1 ∈ A) ≠ (x ∈ A)) ⊆ S1 ∪ S2 := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, ne_eq] at hx
      simp only [mem_union, S1, S2, mem_filter, mem_univ, true_and]
      by_cases ha : x + 1 ∈ A <;> by_cases hb : x ∈ A <;> simp_all
    have h1 : S1.card = ((A.image (· + 1)) \ A).card := by
      rw [← card_sdiff_add_inv A]
      refine card_bij (fun x _ => x + 1) ?_ ?_ ?_
      · intro x hx
        simp only [S1, mem_filter, mem_univ, true_and] at hx
        exact mem_filter.mpr ⟨hx.1, by simpa using hx.2⟩
      · intro x _ y _ hxy; exact add_right_cancel hxy
      · intro y hy
        simp only [mem_filter] at hy
        exact ⟨y - 1, by simp [S1, hy.1, hy.2], sub_add_cancel y 1⟩
    have h2 : S2.card = ((A.image (· + 1)) \ A).card := by
      refine card_bij (fun x _ => x + 1) ?_ ?_ ?_
      · intro x hx
        simp only [S2, mem_filter, mem_univ, true_and] at hx
        exact mem_sdiff.mpr ⟨mem_image_of_mem (· + 1) hx.2, hx.1⟩
      · intro x _ y _ hxy; exact add_right_cancel hxy
      · intro y hy
        simp only [mem_sdiff, mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy.1
        exact ⟨x, by simp [S2, hy.2, hx], rfl⟩
    exact (card_le_card hsub).trans ((card_union_le S1 S2).trans (by omega))
  induction h with
  | zero => simp
  | succ h ih =>
    let F1 := univ.filter (fun x : ZMod p =>
      (x + (h : ZMod p) + 1 ∈ A) ≠ (x + (h : ZMod p) ∈ A))
    let F2 := univ.filter (fun x : ZMod p =>
      (x + (h : ZMod p) ∈ A) ≠ (x ∈ A))
    have hsub : univ.filter (fun x : ZMod p =>
        (x + ((h + 1 : ℕ) : ZMod p) ∈ A) ≠ (x ∈ A)) ⊆ F1 ∪ F2 := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, Nat.cast_succ, ← add_assoc, ne_eq] at hx
      simp only [mem_union, F1, F2, mem_filter, mem_univ, true_and, ne_eq]
      by_contra hnot
      push Not at hnot
      exact hx (hnot.1.trans hnot.2)
    have hF1 : F1.card = (univ.filter (fun x : ZMod p => (x + 1 ∈ A) ≠ (x ∈ A))).card := by
      refine card_bij (fun x _ => x + (h : ZMod p)) ?_ ?_ ?_
      · intro x hx
        simp only [F1, mem_filter, mem_univ, true_and] at hx
        exact mem_filter.mpr ⟨mem_univ _, hx⟩
      · intro x _ y _ hxy; exact add_right_cancel hxy
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨y - (h : ZMod p), ?_, sub_add_cancel y _⟩
        simp only [F1, mem_filter, mem_univ, true_and, sub_add_cancel]
        exact hy
    have hcard_le := (card_le_card hsub).trans (card_union_le F1 F2)
    rw [hF1] at hcard_le
    calc
      (univ.filter (fun x : ZMod p =>
          (x + ((h + 1 : ℕ) : ZMod p) ∈ A) ≠ (x ∈ A))).card
        ≤ (univ.filter (fun x : ZMod p => (x + 1 ∈ A) ≠ (x ∈ A))).card + F2.card := hcard_le
      _ ≤ 2 * ((A.image (· + 1)) \ A).card + 2 * h * ((A.image (· + 1)) \ A).card :=
          Nat.add_le_add h1_bound ih
      _ = 2 * (h + 1) * ((A.image (· + 1)) \ A).card := by ring

/-! Part 2: Non-wrapping cubic-run bound and short symmetric windows -/

private lemma cube_mem_finset_nat_le (N : ℕ) :
    ∀ k (S : Finset ℕ), S.card = k → (∀ x ∈ S, 1 ≤ x) →
      8 * ((range N).filter (fun x => x ^ 3 ∈ S)).card ≤
        24 * (S.filter (fun x => x - 1 ∉ S)).card + S.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSk hpos
    by_cases hS : S.Nonempty
    · let m := S.min' hS
      have hm_mem : m ∈ S := min'_mem S hS
      have hm_pos : 1 ≤ m := hpos m hm_mem
      have hex : ∃ t : ℕ, m + t ∉ S := by
        refine ⟨S.max' hS + 1 - m, ?_⟩
        intro hmem
        have := le_max' S _ hmem
        have hm_le := min'_le S _ (max'_mem S hS)
        omega
      classical
      let r := Nat.find hex
      have hr_spec : m + r ∉ S := Nat.find_spec hex
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        exact hr_spec (by simpa [this] using hm_mem)
      let I := Ico m (m + r)
      have hI_sub : I ⊆ S := by
        intro y hy
        simp only [I, mem_Ico] at hy
        by_contra hny
        have := Nat.find_min hex (m := y - m) (by omega)
        exact this (by simpa [show m + (y - m) = y by omega] using hny)
      let S' := S \ I
      have hI_card : I.card = r := by simp [I]
      have hS'_card : S'.card + r = S.card := by
        rw [← hI_card]
        exact card_sdiff_add_card_eq_card hI_sub
      have hS'_lt : S'.card < k := by omega
      have hS'_pos : ∀ x ∈ S', 1 ≤ x := fun x hx => hpos x (sdiff_subset hx)
      have hrec := ih S'.card hS'_lt S' rfl hS'_pos
      have hm_bd : m ∈ S.filter (fun x => x - 1 ∉ S) := by
        refine mem_filter.mpr ⟨hm_mem, ?_⟩
        intro hpred
        have := min'_le S _ hpred
        omega
      have hbd_sub : S'.filter (fun x => x - 1 ∉ S') ⊆
          (S.filter (fun x => x - 1 ∉ S)).erase m := by
        intro x hx
        simp only [mem_filter, S', mem_sdiff] at hx
        refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hx.1.1, ?_⟩⟩
        · intro hxm
          exact hx.1.2 (by simp only [I, mem_Ico, hxm]; omega)
        · intro hpred
          by_cases hIpred : x - 1 ∈ I
          · simp only [I, mem_Ico] at hIpred
            have hx_ge : m + 1 ≤ x := by omega
            have hx_le : x ≤ m + r := by omega
            by_cases hxe : x = m + r
            · exact hr_spec (hxe ▸ hx.1.1)
            · exact hx.1.2 (mem_Ico.mpr ⟨by omega, by omega⟩)
          · exact hx.2 ⟨hpred, hIpred⟩
      have hbd_le : (S'.filter (fun x => x - 1 ∉ S')).card + 1 ≤
          (S.filter (fun x => x - 1 ∉ S)).card := by
        have := card_le_card hbd_sub
        rw [card_erase_of_mem hm_bd] at this
        have hpos_bd : 1 ≤ (S.filter (fun x => x - 1 ∉ S)).card :=
          card_pos.mpr ⟨m, hm_bd⟩
        omega
      let CI := (range N).filter (fun x => x ^ 3 ∈ I)
      have hCI_le : 8 * CI.card ≤ 24 + r := by
        by_cases hCI : CI.Nonempty
        · let a := CI.min' hCI
          let b := CI.max' hCI
          have ha : a ∈ CI := min'_mem CI hCI
          have hb : b ∈ CI := max'_mem CI hCI
          have hab : a ≤ b := min'_le CI b hb
          have ha3 : a ^ 3 ∈ I := (mem_filter.mp ha).2
          have hb3 : b ^ 3 ∈ I := (mem_filter.mp hb).2
          simp only [I, mem_Ico] at ha3 hb3
          have hsub_CI : CI ⊆ Icc a b := fun x hx =>
            mem_Icc.mpr ⟨min'_le CI x hx, le_max' CI x hx⟩
          have hcard_CI : CI.card ≤ (b - a) + 1 := by
            have := card_le_card hsub_CI
            simp only [Nat.card_Icc] at this
            omega
          let d := b - a
          have hd_eq : b = a + d := (Nat.add_sub_cancel' hab).symm
          have hd3 : d ^ 3 < r := by
            rw [hd_eq] at hb3
            have hbin : a ^ 3 + d ^ 3 ≤ (a + d) ^ 3 := by
              have : (a + d) ^ 3 = a ^ 3 + d ^ 3 + 3 * a ^ 2 * d + 3 * a * d ^ 2 := by ring
              omega
            omega
          have h8d : 8 * d ≤ 16 + r := by
            by_cases hd2 : d ≤ 2
            · omega
            · have hd3_ge : 3 ≤ d := by omega
              have hsq9 : 9 ≤ d ^ 2 := Nat.mul_le_mul hd3_ge hd3_ge |> fun h => by
                simpa [pow_two] using h
              have : 9 * d ≤ d ^ 3 := by
                have := Nat.mul_le_mul_right d hsq9
                simpa [pow_succ, pow_two, mul_assoc] using this
              omega
          omega
        · rw [not_nonempty_iff_eq_empty.mp hCI]
          simp
      have hsplit : ((range N).filter (fun x => x ^ 3 ∈ S)).card =
          CI.card + ((range N).filter (fun x => x ^ 3 ∈ S')).card := by
        have hdisj : Disjoint CI ((range N).filter (fun x => x ^ 3 ∈ S')) := by
          rw [disjoint_left]
          intro x hx1 hx2
          exact (mem_sdiff.mp (mem_filter.mp hx2).2).2 (mem_filter.mp hx1).2
        have hunion : (range N).filter (fun x => x ^ 3 ∈ S) =
            CI ∪ (range N).filter (fun x => x ^ 3 ∈ S') := by
          ext x
          simp only [CI, S', mem_union, mem_filter, mem_sdiff]
          constructor
          · rintro ⟨hxN, hxS⟩
            by_cases hxI : x ^ 3 ∈ I
            · exact Or.inl ⟨hxN, hxI⟩
            · exact Or.inr ⟨hxN, hxS, hxI⟩
          · rintro (⟨hxN, hxI⟩ | ⟨hxN, hxS, _⟩)
            · exact ⟨hxN, hI_sub hxI⟩
            · exact ⟨hxN, hxS⟩
        rw [hunion, card_union_of_disjoint hdisj]
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp

private lemma nat_cube_hits_in_window {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (A : Finset (ZMod p)) (K : ℕ) (hK : K ≤ 100 * Nat.sqrt p)
    (hwin : ∀ x ∈ A, min x.val (-x).val ≤ K) :
    let Ap : Finset ℕ := (Icc 1 K).filter (fun n => (n : ZMod p) ∈ A)
    let S0 : Finset ℕ := Ap.filter (fun n => 3 * n ^ 2 + 3 * n + 1 ≤ 2 * K ∧ ((n : ZMod p) ^ 3) ∈ A)
    8 * S0.card ≤ 24 * (((A.image (· + 1)) \ A).card + 1) + Ap.card := by
  intro Ap S0
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := by
    have : 10 ^ 10 * 10 ^ 10 ≤ p := by omega
    exact Nat.le_sqrt.mpr this
  have hKp : 2 * K < p := by
    have : 200 * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p := by nlinarith
    omega
  have hsub : S0 ⊆ (range p).filter (fun n => n ^ 3 ∈ Ap) := by
    intro n hn
    simp only [S0, Ap, mem_filter, mem_Icc, mem_range] at hn ⊢
    have hn_leK : n ≤ K := hn.1.1.2
    have hn_pos : 1 ≤ n := hn.1.1.1
    have hn_ltp : n < p := by omega
    have hcube_lt : 2 * n ^ 3 < p := by
      have hsq : n ^ 2 ≤ 2 * K := by nlinarith
      have h1000 : 1000 * n ≤ Nat.sqrt p := by
        have hsq1 : (1000 * n) ^ 2 ≤ Nat.sqrt p * Nat.sqrt p := by
          have : (1000 * n) ^ 2 = 1000000 * n ^ 2 := by ring
          have : 2 * K ≤ 200 * Nat.sqrt p := by omega
          nlinarith
        nlinarith
      have hn3 : 2 * n ^ 3 ≤ 400 * n * Nat.sqrt p := by
        have : n ^ 3 = n * n ^ 2 := by ring
        nlinarith
      have : 400 * n * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p := by nlinarith
      omega
    have hcube_val : ((n : ZMod p) ^ 3).val = n ^ 3 := by
      rw [← Nat.cast_pow, ZMod.val_natCast_of_lt (by omega)]
    have hneg_val : (-((n : ZMod p) ^ 3)).val = p - n ^ 3 := by
      rw [ZMod.neg_val]
      have hne : (n : ZMod p) ^ 3 ≠ 0 := by
        intro hz
        have := congrArg ZMod.val hz
        rw [hcube_val, ZMod.val_zero] at this
        have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_pos
        omega
      rw [if_neg hne, hcube_val]
    have hmin := hwin ((n : ZMod p) ^ 3) hn.2.2
    rw [hcube_val, hneg_val] at hmin
    have hleK : n ^ 3 ≤ K := by omega
    refine ⟨hn_ltp, ⟨Nat.one_le_pow 3 n hn_pos, hleK⟩, by simpa [Nat.cast_pow] using hn.2.2⟩
  have hmain := cube_mem_finset_nat_le p Ap.card Ap rfl
    (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).1)
  have hbd : (Ap.filter (fun n => n - 1 ∉ Ap)).card ≤ ((A.image (· + 1)) \ A).card + 1 := by
    let B := (Ap.filter (fun n => n - 1 ∉ Ap)).erase 1
    have hB_sub : B.image (fun n : ℕ => (n : ZMod p)) ⊆
        A.filter (fun x => x - 1 ∉ A) := by
      intro x hx
      rcases mem_image.mp hx with ⟨n, hn, rfl⟩
      simp only [B, Ap, mem_erase, mem_filter, mem_Icc] at hn
      refine mem_filter.mpr ⟨hn.2.1.2, ?_⟩
      intro hmemA
      have hcast : ((n - 1 : ℕ) : ZMod p) = (n : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hn.2.2 ⟨⟨by omega, by omega⟩, hcast.symm ▸ hmemA⟩
    have hB_inj : Set.InjOn (fun n : ℕ => (n : ZMod p)) (B : Set ℕ) := by
      intro a ha b hb hab
      simp only [B, Ap, mem_coe, mem_erase, mem_filter, mem_Icc] at ha hb
      have h1 : a < p := by omega
      have h2 : b < p := by omega
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    have hB_le : B.card ≤ ((A.image (· + 1)) \ A).card := by
      rw [← card_sdiff_add_inv A, ← card_image_of_injOn hB_inj]
      exact card_le_card hB_sub
    by_cases h1 : 1 ∈ Ap.filter (fun n => n - 1 ∉ Ap)
    · have hbe : B.card + 1 = (Ap.filter (fun n => n - 1 ∉ Ap)).card := card_erase_add_one h1
      omega
    · rw [show B = Ap.filter (fun n => n - 1 ∉ Ap) from erase_eq_of_notMem h1] at hB_le
      omega
  have hle_sub := card_le_card hsub
  omega

private lemma zmod_signed_rep {p : ℕ} [Fact p.Prime] (K : ℕ) (y : ZMod p)
    (hy : min y.val (-y).val ≤ K) :
    ∃ z : ℤ, |z| ≤ (K : ℤ) ∧ (z : ZMod p) = y := by
  rcases min_le_iff.mp hy with h1 | h2
  · exact ⟨(y.val : ℤ), by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h1,
      by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  · exact ⟨-((-y).val : ℤ), by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h2,
      by rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]⟩

private lemma int_dvd_bucket {p : ℕ} [Fact p.Prime] (M W Tmax : ℕ) (z : ℤ)
    (hdiv : (p : ℤ) ∣ (M : ℤ) - z)
    (hz : |z| ≤ (W : ℤ))
    (hW : W < p)
    (hT : (M : ℤ) + (W : ℤ) < ((Tmax : ℤ) + 1) * (p : ℤ)) :
    M ≤ W ∨ ∃ t ∈ Icc 1 Tmax, t * p ≤ M + W ∧ M ≤ t * p + W := by
  obtain ⟨t, ht⟩ := hdiv
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlo : t * (p : ℤ) ≤ (M : ℤ) + (W : ℤ) := by linarith [(abs_le.mp hz).1]
  have hhi : (M : ℤ) ≤ t * (p : ℤ) + (W : ℤ) := by linarith [(abs_le.mp hz).2]
  have ht_nn : 0 ≤ t := by
    by_contra hneg
    have hmul : t * (p : ℤ) ≤ (-1) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : t ≤ -1) hp_pos.le
    have hWz : (W : ℤ) < (p : ℤ) := by exact_mod_cast hW
    linarith
  have ht_le : t ≤ (Tmax : ℤ) := by
    by_contra hgt
    have hmul : ((Tmax : ℤ) + 1) * (p : ℤ) ≤ t * (p : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : (Tmax : ℤ) + 1 ≤ t) hp_pos.le
    linarith
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul, zero_add] at hhi
    exact Or.inl (by exact_mod_cast hhi)
  · have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht_nn
    refine Or.inr ⟨t.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · have : ((t.toNat : ℕ) : ℤ) * (p : ℤ) ≤ (M : ℤ) + (W : ℤ) := by rwa [htn]
      exact_mod_cast this
    · have : (M : ℤ) ≤ ((t.toNat : ℕ) : ℤ) * (p : ℤ) + (W : ℤ) := by rwa [htn]
      exact_mod_cast this

private lemma card_le_of_prop_cover (S S0 : Finset ℕ) (T : Finset ℕ)
    (Q : ℕ → ℕ → Prop) [∀ t, DecidablePred (Q t)] (B : ℕ)
    (hcov : ∀ n ∈ S, n ∈ S0 ∨ ∃ t ∈ T, Q t n)
    (hbd : ∀ t ∈ T, (S.filter (Q t)).card ≤ B) :
    S.card ≤ S0.card + T.card * B := by
  have hsub : S ⊆ S0 ∪ T.biUnion (fun t => S.filter (Q t)) := by
    intro n hn
    rcases hcov n hn with h0 | ⟨t, ht, hQ⟩
    · exact mem_union_left _ h0
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hn, hQ⟩⟩)
  calc
    S.card ≤ (S0 ∪ T.biUnion (fun t => S.filter (Q t))).card := card_le_card hsub
    _ ≤ S0.card + (T.biUnion (fun t => S.filter (Q t))).card := card_union_le _ _
    _ ≤ S0.card + ∑ t ∈ T, (S.filter (Q t)).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ S0.card + ∑ _t ∈ T, B := Nat.add_le_add_left (sum_le_sum hbd) _
    _ = S0.card + T.card * B := by simp

private lemma short_window_step {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (A : Finset (ZMod p)) (n : ℕ)
    (hwin : ∀ x ∈ A, min x.val (-x).val ≤ 100 * Nat.sqrt p)
    (hnK : n ≤ 100 * Nat.sqrt p)
    (h1 : (n : ZMod p) ^ 3 ∈ A) (h2 : ((n + 1 : ℕ) : ZMod p) ^ 3 ∈ A) :
    3 * n ^ 2 + 3 * n + 1 ≤ 2 * (100 * Nat.sqrt p) ∨
      ∃ t ∈ Icc 1 30001,
        t * p ≤ 3 * n ^ 2 + 3 * n + 1 + 2 * (100 * Nat.sqrt p) ∧
          3 * n ^ 2 + 3 * n + 1 ≤ t * p + 2 * (100 * Nat.sqrt p) := by
  let K := 100 * Nat.sqrt p
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  have hKp : 2 * K < p := by
    have : 200 * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  obtain ⟨z1, hz1, hz1eq⟩ := zmod_signed_rep K ((n : ZMod p) ^ 3) (hwin _ h1)
  obtain ⟨z2, hz2, hz2eq⟩ := zmod_signed_rep K (((n + 1 : ℕ) : ZMod p) ^ 3) (hwin _ h2)
  have hdiff_mod : ((((3 * n ^ 2 + 3 * n + 1 : ℕ) : ℤ) - (z2 - z1) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hz2eq, hz1eq]
    push_cast
    ring
  have hdvd : (p : ℤ) ∣ ((3 * n ^ 2 + 3 * n + 1 : ℕ) : ℤ) - (z2 - z1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff_mod
  have hz_abs : |z2 - z1| ≤ ((2 * K : ℕ) : ℤ) := by
    have := abs_sub z2 z1
    push_cast; linarith
  have hT : ((3 * n ^ 2 + 3 * n + 1 : ℕ) : ℤ) + ((2 * K : ℕ) : ℤ) <
      ((30001 : ℤ) + 1) * (p : ℤ) := by
    have hsq : (Nat.sqrt p : ℤ) ^ 2 ≤ (p : ℤ) := by
      have : (Nat.sqrt p : ℤ) * (Nat.sqrt p : ℤ) ≤ (p : ℤ) := by exact_mod_cast hsqrt_le
      linarith [sq (Nat.sqrt p : ℤ)]
    have hsg : (10 ^ 10 : ℤ) ≤ (Nat.sqrt p : ℤ) := by exact_mod_cast hsqrt_ge
    have hKz : (K : ℤ) = 100 * (Nat.sqrt p : ℤ) := by simp [K]
    have hnz : (n : ℤ) ≤ (K : ℤ) := by exact_mod_cast hnK
    have hn2 : (n : ℤ) ^ 2 ≤ (K : ℤ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnz 2
    have hK2 : (K : ℤ) ^ 2 ≤ 10000 * (p : ℤ) := by rw [hKz]; linarith
    have hlin : 5 * (K : ℤ) + 1 < (p : ℤ) := by
      have h501 : (501 : ℤ) ≤ (Nat.sqrt p : ℤ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h501 (by linarith : (0 : ℤ) ≤ (Nat.sqrt p : ℤ))
      rw [hKz]; linarith [sq (Nat.sqrt p : ℤ)]
    push_cast; linarith
  exact int_dvd_bucket (3 * n ^ 2 + 3 * n + 1) (2 * K) 30001 (z2 - z1) hdvd hz_abs hKp hT

private lemma short_window_bound {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p) (hp3 : p % 3 = 2)
    (A : Finset (ZMod p)) (hsym : ∀ x, -x ∈ A ↔ x ∈ A) (hcard : 10 ^ 10 < A.card)
    (hwin : ∀ x ∈ A, min x.val (-x).val ≤ 100 * Nat.sqrt p) :
    (A.card : ℝ) ≤ 16 * ((((A.image (· + 1)) \ A).card : ℝ) +
      (((A.image (· ^ 3)) \ A).card : ℝ)) := by
  let K := 100 * Nat.sqrt p
  let Ap : Finset ℕ := (Icc 1 K).filter (fun n => (n : ZMod p) ∈ A)
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  have hsqrt_gt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hKp : 2 * K < p := by
    have : 200 * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p := by nlinarith
    omega
  have hA_le_Ap : A.card ≤ 2 * Ap.card + 1 := by
    let Am := Ap.image (fun n : ℕ => -(n : ZMod p))
    let Apz := Ap.image (fun n : ℕ => (n : ZMod p))
    have hsub : A ⊆ ({0} : Finset (ZMod p)) ∪ Apz ∪ Am := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hmin := hwin x hx
        rcases min_le_iff.mp hmin with h1 | h2
        · have hx_pos : 1 ≤ x.val :=
            Nat.one_le_iff_ne_zero.mpr (fun hz => hx0 (zmod_eq_zero_of_val hz))
          have hmem : x.val ∈ Ap :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hx_pos, h1⟩, by simpa using hx⟩
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x.val, hmem, by simp⟩))
        · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
          have hnx_pos : 1 ≤ (-x).val :=
            Nat.one_le_iff_ne_zero.mpr (fun hz => hnx0 (zmod_eq_zero_of_val hz))
          have hmem : (-x).val ∈ Ap :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hnx_pos, h2⟩, by simpa using (hsym x).mpr hx⟩
          exact mem_union_right _ (mem_image.mpr ⟨(-x).val, hmem, by simp⟩)
    calc
      A.card ≤ (({0} : Finset (ZMod p)) ∪ Apz ∪ Am).card := card_le_card hsub
      _ ≤ (({0} : Finset (ZMod p)) ∪ Apz).card + Am.card := card_union_le _ _
      _ ≤ (({0} : Finset (ZMod p)).card + Apz.card) + Am.card :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (1 + Ap.card) + Ap.card := by
          simp only [card_singleton]
          exact Nat.add_le_add (Nat.add_le_add_left card_image_le 1) card_image_le
      _ = 2 * Ap.card + 1 := by omega
  let Eadd := ((A.image (· + 1)) \ A).card
  let Ecube := ((A.image (· ^ 3)) \ A).card
  let S2 : Finset ℕ := Ap.filter (fun n => (n + 1 : ℕ) ∈ Ap ∧ (n : ZMod p) ^ 3 ∈ A ∧
    ((n + 1 : ℕ) : ZMod p) ^ 3 ∈ A)
  have hS2_lb : Ap.card ≤ S2.card + Eadd + 2 * Ecube + 1 := by
    let B1 : Finset ℕ := Ap.filter (fun n => n ≠ K ∧ (n + 1 : ℕ) ∉ Ap)
    let B2 : Finset ℕ := Ap.filter (fun n => (n : ZMod p) ^ 3 ∉ A)
    let B3' : Finset ℕ := Ap.filter (fun n => (n + 1 : ℕ) ∈ Ap ∧ ((n + 1 : ℕ) : ZMod p) ^ 3 ∉ A)
    have hB1_le : B1.card ≤ Eadd := by
      have hinj : Set.InjOn (fun n : ℕ => ((n + 1 : ℕ) : ZMod p)) (B1 : Set ℕ) := by
        intro a ha b hb hab
        simp only [B1, Ap, mem_coe, mem_filter, mem_Icc] at ha hb
        have h1 : a + 1 < p := by omega
        have h2 : b + 1 < p := by omega
        have := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
        omega
      have hsub1 : B1.image (fun n : ℕ => ((n + 1 : ℕ) : ZMod p)) ⊆ (A.image (· + 1)) \ A := by
        intro y hy
        rcases mem_image.mp hy with ⟨n, hn, rfl⟩
        simp only [B1, Ap, mem_filter, mem_Icc] at hn
        refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(n : ZMod p), hn.1.2, by simp [Nat.cast_succ]⟩, ?_⟩
        intro hyA
        exact hn.2.2 ⟨⟨by omega, by omega⟩, hyA⟩
      rw [← card_image_of_injOn hinj]
      exact card_le_card hsub1
    have hAp_inj : Set.InjOn (fun n : ℕ => (n : ZMod p)) (Ap : Set ℕ) := by
      intro a ha b hb hab
      simp only [Ap, mem_coe, mem_filter, mem_Icc] at ha hb
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    have hB2_le : B2.card ≤ Ecube := by
      have hinj2 : Set.InjOn (fun n : ℕ => (n : ZMod p) ^ 3) (B2 : Set ℕ) := by
        intro a ha b hb hab
        have hba : (a : ZMod p) = (b : ZMod p) :=
          (OMA.R_mo_168426_R1.cubePerm hp3).injective hab
        exact hAp_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 hba
      rw [← card_image_of_injOn hinj2]
      refine card_le_card ?_
      intro y hy
      rcases mem_image.mp hy with ⟨n, hn, rfl⟩
      simp only [B2, Ap, mem_filter] at hn
      exact mem_sdiff.mpr ⟨mem_image_of_mem (· ^ 3) hn.1.2, hn.2⟩
    have hsub' : Ap ⊆ S2 ∪ {K} ∪ B1 ∪ B2 ∪ B3' := by
      intro n hn
      by_cases hKeq : n = K
      · simp [hKeq]
      · by_cases h1 : (n + 1 : ℕ) ∈ Ap
        · by_cases h2 : (n : ZMod p) ^ 3 ∈ A
          · by_cases h3 : ((n + 1 : ℕ) : ZMod p) ^ 3 ∈ A
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_union_left _ (mem_filter.mpr ⟨hn, h1, h2, h3⟩))))
            · exact mem_union_right _ (mem_filter.mpr ⟨hn, h1, h3⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn, h2⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hn, hKeq, h1⟩)))
    have hB3'_le : B3'.card ≤ Ecube := by
      have hinj3 : Set.InjOn (fun n : ℕ => ((n + 1 : ℕ) : ZMod p) ^ 3) (B3' : Set ℕ) := by
        intro a ha b hb hab
        have hba : ((a + 1 : ℕ) : ZMod p) = ((b + 1 : ℕ) : ZMod p) :=
          (OMA.R_mo_168426_R1.cubePerm hp3).injective hab
        simp only [B3', Ap, mem_coe, mem_filter, mem_Icc] at ha hb
        have := congrArg ZMod.val hba
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
        omega
      rw [← card_image_of_injOn hinj3]
      refine card_le_card ?_
      intro y hy
      rcases mem_image.mp hy with ⟨n, hn, rfl⟩
      simp only [B3', Ap, mem_filter] at hn
      exact mem_sdiff.mpr ⟨mem_image_of_mem (· ^ 3) hn.2.1.2, hn.2.2⟩
    have hc := card_le_card hsub'
    have u1 := card_union_le (S2 ∪ {K} ∪ B1 ∪ B2) B3'
    have u2 := card_union_le (S2 ∪ {K} ∪ B1) B2
    have u3 := card_union_le (S2 ∪ {K}) B1
    have u4 := card_union_le S2 {K}
    simp only [card_singleton] at u4
    omega
  -- Split S2 into t = 0 and 1 ≤ t ≤ 30001 buckets.
  let S0 := Ap.filter (fun n => 3 * n ^ 2 + 3 * n + 1 ≤ 2 * K ∧ (n : ZMod p) ^ 3 ∈ A)
  have hS0_le : 8 * S0.card ≤ 24 * (Eadd + 1) + Ap.card :=
    nat_cube_hits_in_window hp A K le_rfl hwin
  let bucket (t : ℕ) := S2.filter (fun n =>
    t * p ≤ 3 * n ^ 2 + 3 * n + 1 + 2 * K ∧ 3 * n ^ 2 + 3 * n + 1 ≤ t * p + 2 * K)
  have hbucket_le (t : ℕ) (ht : t ∈ Icc 1 30001) : (bucket t).card ≤ 201 := by
    by_cases hne : (bucket t).Nonempty
    · let a := (bucket t).min' hne
      let b := (bucket t).max' hne
      have ha := mem_filter.mp (min'_mem (bucket t) hne)
      have hb := mem_filter.mp (max'_mem (bucket t) hne)
      have hab : a ≤ b := min'_le (bucket t) b (max'_mem (bucket t) hne)
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      have ha_lb : p ≤ 2 * (3 * a ^ 2 + 3 * a + 1) := by
        have h1p : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega)
        have h4K : 4 * K ≤ p := by
          have : 400 * Nat.sqrt p ≤ Nat.sqrt p * Nat.sqrt p :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have h1 : t * p ≤ 3 * a ^ 2 + 3 * a + 1 + 2 * K := ha.2.1
        omega
      have ha_ge : Nat.sqrt p ≤ 3 * a := by
        by_contra hlt
        have hlt1 : 3 * a + 1 ≤ Nat.sqrt p := by omega
        have hsqa : 9 * a ^ 2 + 6 * a + 1 ≤ p := by
          have h1 : (3 * a + 1) * (3 * a + 1) ≤ Nat.sqrt p * Nat.sqrt p :=
            Nat.mul_le_mul hlt1 hlt1
          calc 9 * a ^ 2 + 6 * a + 1 = (3 * a + 1) * (3 * a + 1) := by ring
            _ ≤ Nat.sqrt p * Nat.sqrt p := h1
            _ ≤ p := hsqrt_le
        have : 2 * (3 * a ^ 2 + 3 * a + 1) < p := by
          by_cases ha0 : a = 0
          · rw [ha0] at ha_lb; norm_num at ha_lb; omega
          · have ha1 : 1 ≤ a := by omega
            have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
            omega
        omega
      have hdiff : 3 * (b ^ 2 - a ^ 2) + 3 * (b - a) ≤ 4 * K := by
        have h1 : t * p ≤ 3 * a ^ 2 + 3 * a + 1 + 2 * K := ha.2.1
        have h2 : 3 * b ^ 2 + 3 * b + 1 ≤ t * p + 2 * K := hb.2.2
        have h3 : 3 * a ^ 2 ≤ 3 * b ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hab 2)
        omega
      have hba : b - a ≤ 200 := by
        have hfact : 6 * a * (b - a) ≤ 3 * (b ^ 2 - a ^ 2) + 3 * (b - a) := by
          let d := b - a
          have hb_eq : b = a + d := (Nat.add_sub_cancel' hab).symm
          have hsub_sq : b ^ 2 - a ^ 2 = 2 * a * d + d ^ 2 := by
            rw [hb_eq]
            have : (a + d) ^ 2 = a ^ 2 + (2 * a * d + d ^ 2) := by ring
            omega
          rw [hsub_sq]
          calc
            6 * a * d = 3 * (2 * a * d) := by ring
            _ ≤ 3 * (2 * a * d + d ^ 2) + 3 * d := by omega
        have h2sp : 2 * Nat.sqrt p * (b - a) ≤ 400 * Nat.sqrt p := by
          have h1 : 2 * Nat.sqrt p * (b - a) ≤ 6 * a * (b - a) :=
            Nat.mul_le_mul_right (b - a) (by omega)
          omega
        by_contra hgt
        have h201 : 201 ≤ b - a := by omega
        have hbig : 2 * Nat.sqrt p * 201 ≤ 2 * Nat.sqrt p * (b - a) :=
          Nat.mul_le_mul_left (2 * Nat.sqrt p) h201
        omega
      have hsub_b : bucket t ⊆ Icc a b := fun n hn =>
        mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
      have := card_le_card hsub_b
      simp only [Nat.card_Icc] at this
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hS2_ub : S2.card ≤ S0.card + 30001 * 201 := by
    have hcov : ∀ n ∈ S2, n ∈ S0 ∨ ∃ t ∈ Icc 1 30001,
        t * p ≤ 3 * n ^ 2 + 3 * n + 1 + 2 * K ∧ 3 * n ^ 2 + 3 * n + 1 ≤ t * p + 2 * K := by
      intro n hn
      have hn_mem : n ∈ Ap := (mem_filter.mp hn).1
      have hn_prop := (mem_filter.mp hn).2
      have hn_leK : n ≤ K := (mem_Icc.mp (mem_filter.mp hn_mem).1).2
      exact (short_window_step hp A n hwin hn_leK hn_prop.2.1 hn_prop.2.2).imp
        (fun h0 => mem_filter.mpr ⟨hn_mem, h0, hn_prop.2.1⟩) id
    have hraw := card_le_of_prop_cover S2 S0 (Icc 1 30001)
      (fun t n => t * p ≤ 3 * n ^ 2 + 3 * n + 1 + 2 * K ∧
        3 * n ^ 2 + 3 * n + 1 ≤ t * p + 2 * K) 201 hcov hbucket_le
    simpa [Nat.card_Icc] using hraw
  have hnat : A.card ≤ 16 * (Eadd + Ecube) := by omega
  exact_mod_cast hnat

/-! Part 3: Discrete exponential sums, quadratic Gauss sum, and Van der Corput -/

private noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I)

private lemma ep_zero (p : ℕ) : ep p 0 = 1 := by simp [ep]

private lemma norm_ep (p : ℕ) (x : ZMod p) : ‖ep p x‖ = 1 := by
  unfold ep
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ep_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold ep
  rw [← Complex.exp_add]
  have hval : ((x + y).val : ℝ) = (x.val : ℝ) + (y.val : ℝ) -
      (((x.val + y.val) / p : ℕ) : ℝ) * (p : ℝ) := by
    have hdiv := Nat.div_add_mod (x.val + y.val) p
    have hm : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
    have hnat : (x + y).val + ((x.val + y.val) / p) * p = x.val + y.val := by
      have := hdiv
      rw [mul_comm] at this
      omega
    have : ((x + y).val : ℝ) + (((x.val + y.val) / p : ℕ) : ℝ) * (p : ℝ) =
        (x.val : ℝ) + (y.val : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp :
      (((2 * Real.pi * ((x + y).val : ℝ) / (p : ℝ)) : ℝ) * Complex.I) =
      (((2 * Real.pi * (x.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I +
       ((2 * Real.pi * (y.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I) -
      (((x.val + y.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]
    push_cast
    field_simp [hp]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]

private lemma ep_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ep p (-x) = star (ep p x) := by
  have h1 : ep p (-x) * ep p x = 1 := by rw [← ep_add, neg_add_cancel, ep_zero]
  have h2 : star (ep p x) * ep p x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]
    norm_num
  have hne : ep p x ≠ 0 := by
    intro hz
    have := norm_ep p x
    simp [hz] at this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma ep_natCast {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ep p (n : ZMod p) =
      Complex.exp (((2 * Real.pi * (n : ℝ) / (p : ℝ)) : ℝ) * Complex.I) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold ep
  have hval : ((n : ZMod p).val : ℝ) = (n : ℝ) - ((n / p : ℕ) : ℝ) * (p : ℝ) := by
    have hdiv := Nat.div_add_mod n p
    have hm : (n : ZMod p).val = n % p := ZMod.val_natCast p n
    have hnat : (n : ZMod p).val + (n / p) * p = n := by
      have := hdiv
      rw [mul_comm] at this
      omega
    have : ((n : ZMod p).val : ℝ) + ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hexp :
      (((2 * Real.pi * ((n : ZMod p).val : ℝ) / (p : ℝ)) : ℝ) * Complex.I) =
      (((2 * Real.pi * (n : ℝ) / (p : ℝ)) : ℝ) * Complex.I) -
      ((n / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]
    push_cast
    field_simp [hp]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]

private lemma norm_ep_sub_one {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ‖ep p a - 1‖ = 2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)) := by
  let θ : ℝ := Real.pi * (a.val : ℝ) / (p : ℝ)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi := by
    have hlt : (a.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast (ZMod.val_lt a).le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    calc
      Real.pi * (a.val : ℝ) / (p : ℝ) ≤ Real.pi * (p : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt Real.pi_pos.le) hp_pos.le
      _ = Real.pi := mul_div_cancel_right₀ Real.pi hp_pos.ne'
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_le
  have hfac : ep p a - 1 = Complex.exp ((θ : ℂ) * Complex.I) *
      (2 * (Real.sin θ : ℂ) * Complex.I) := by
    unfold ep
    have h2θ : ((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) * Complex.I =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [h2θ, Complex.exp_add, show Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]]
    congr 1
    rw [show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul]
  rw [Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsin_nn, Complex.norm_I, mul_one]

private lemma sum_ep_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∑ x : ZMod p, ep p (a * x)) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, ep_zero]
  · rw [if_neg ha]
    have hshift : ep p a * ∑ x : ZMod p, ep p (a * x) = ∑ x : ZMod p, ep p (a * x) := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => ep p (a * x)))
      apply sum_congr rfl
      intro x _
      change ep p a * ep p (a * x) = ep p (a * (x + 1))
      rw [← ep_add, mul_add, mul_one, add_comm]
    have hsub : (ep p a - 1) * ∑ x : ZMod p, ep p (a * x) = 0 := by
      linear_combination hshift
    have hne : ep p a - 1 ≠ 0 := by
      intro hz
      have hnorm : ‖ep p a - 1‖ = 0 := by simp [hz]
      rw [norm_ep_sub_one] at hnorm
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hav_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (zmod_eq_zero_of_val h0))
      have hav_lt : a.val < p := ZMod.val_lt a
      have hθ_pos : 0 < Real.pi * (a.val : ℝ) / (p : ℝ) := by positivity
      have hθ_lt : Real.pi * (a.val : ℝ) / (p : ℝ) < Real.pi := by
        have : (a.val : ℝ) < (p : ℝ) := by exact_mod_cast hav_lt
        calc
          Real.pi * (a.val : ℝ) / (p : ℝ) < Real.pi * (p : ℝ) / (p : ℝ) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this Real.pi_pos) hp_pos
          _ = Real.pi := mul_div_cancel_right₀ Real.pi hp_pos.ne'
      have hsin_pos : 0 < Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma quad_gauss_norm_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a b : ZMod p) (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ep p (a * x ^ 2 + b * x)‖ ^ 2 = (p : ℝ) := by
  let S : ℂ := ∑ x : ZMod p, ep p (a * x ^ 2 + b * x)
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcalc : S * star S = (p : ℂ) := by
    simp only [S, star_sum, sum_mul, mul_sum, ← ep_neg]
    calc
      (∑ y : ZMod p, ∑ x : ZMod p, ep p (a * x ^ 2 + b * x) * ep p (-(a * y ^ 2 + b * y)))
        = ∑ y : ZMod p, ∑ x : ZMod p, ep p (a * x ^ 2 + b * x + -(a * y ^ 2 + b * y)) := by
          apply sum_congr rfl; intro y _
          apply sum_congr rfl; intro x _
          rw [← ep_add]
      _ = ∑ y : ZMod p, ∑ z : ZMod p,
            ep p (a * (y + z) ^ 2 + b * (y + z) + -(a * y ^ 2 + b * y)) := by
          apply sum_congr rfl; intro y _
          exact (Equiv.sum_comp (Equiv.addLeft y)
            (fun x => ep p (a * x ^ 2 + b * x + -(a * y ^ 2 + b * y)))).symm
      _ = ∑ z : ZMod p, ep p (a * z ^ 2 + b * z) * ∑ y : ZMod p, ep p ((2 * a * z) * y) := by
          rw [sum_comm]
          apply sum_congr rfl; intro z _
          rw [mul_sum]
          apply sum_congr rfl; intro y _
          rw [← ep_add]
          congr 1; ring
      _ = ∑ z : ZMod p, ep p (a * z ^ 2 + b * z) * (if 2 * a * z = 0 then (p : ℂ) else 0) := by
          apply sum_congr rfl; intro z _
          rw [sum_ep_mul]
      _ = (p : ℂ) := by
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
            have := Nat.le_of_dvd (by decide) hdvd
            have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
            omega
          have hiff (z : ZMod p) : 2 * a * z = 0 ↔ z = 0 := by
            constructor
            · intro hz
              exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2ne ha)
            · intro hz; simp [hz]
          simp_rw [hiff, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
          simp [ep_zero]
  have : ((‖S‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := hsq.trans hcalc
  exact_mod_cast this

private lemma cube_exp_sum_bound {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (A : Finset (ZMod p)) (ξ : ZMod p) (hξ : ξ ≠ 0) (H : ℕ) (hH1 : 1 ≤ H) (hHp : H ≤ p) :
    ‖∑ x ∈ A, ep p (ξ * x ^ 3)‖ ≤
      (((H + 1) * ((A.image (· + 1)) \ A).card : ℕ) : ℝ) +
        Real.sqrt ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ))) := by
  let Eadd := ((A.image (· + 1)) \ A).card
  let S := ∑ x ∈ A, ep p (ξ * x ^ 3)
  let G (x : ZMod p) : ℂ := ∑ h ∈ Icc 1 H, ep p (ξ * (x + (h : ZMod p)) ^ 3)
  let T : ℂ := ∑ x ∈ A, G x
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  -- Step 1: ‖H * S - T‖ ≤ H * (H + 1) * Eadd
  have hHS : (H : ℂ) * S = ∑ h ∈ Icc 1 H, ∑ x : ZMod p,
      (if x + (h : ZMod p) ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) := by
    have hcard : (Icc 1 H).card = H := by simp
    calc
      (H : ℂ) * S = ∑ _h ∈ Icc 1 H, S := by simp [hcard]
      _ = ∑ h ∈ Icc 1 H, ∑ x : ZMod p,
            (if x + (h : ZMod p) ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) := by
          apply sum_congr rfl; intro h _
          have hcomp := Equiv.sum_comp (Equiv.addRight (h : ZMod p))
            (fun y => if y ∈ A then ep p (ξ * y ^ 3) else 0)
          simp only [Equiv.coe_addRight] at hcomp
          exact (show S = ∑ y : ZMod p, if y ∈ A then ep p (ξ * y ^ 3) else 0 by
            simp [S]).trans hcomp.symm
  have hT_eq : T = ∑ h ∈ Icc 1 H, ∑ x : ZMod p,
      (if x ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) := by
    simp only [T, G]
    rw [show (∑ x ∈ A, ∑ h ∈ Icc 1 H, ep p (ξ * (x + (h : ZMod p)) ^ 3)) =
        ∑ h ∈ Icc 1 H, ∑ x ∈ A, ep p (ξ * (x + (h : ZMod p)) ^ 3) from sum_comm]
    apply sum_congr rfl; intro h _
    simp
  have hdiff_le : ‖(H : ℂ) * S - T‖ ≤ ((H * (H + 1) * Eadd : ℕ) : ℝ) := by
    rw [hHS, hT_eq, ← sum_sub_distrib]
    have hsum_h (h : ℕ) :
        ‖∑ x : ZMod p,
            ((if x + (h : ZMod p) ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) -
             (if x ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0))‖ ≤
          ((2 * h * Eadd : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt (x : ZMod p) :
          ‖(if x + (h : ZMod p) ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) -
           (if x ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0)‖ =
          if (x + (h : ZMod p) ∈ A) ≠ (x ∈ A) then (1 : ℝ) else 0 := by
        by_cases h1 : x + (h : ZMod p) ∈ A <;> by_cases h2 : x ∈ A <;>
          simp [h1, h2, norm_ep]
      simp_rw [hpt, sum_boole]
      exact_mod_cast card_shift_symmDiff_le A h
    have hsum1 : ‖∑ h ∈ Icc 1 H,
        ((∑ x : ZMod p, if x + (h : ZMod p) ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0) -
         (∑ x : ZMod p, if x ∈ A then ep p (ξ * (x + (h : ZMod p)) ^ 3) else 0))‖ ≤
        ∑ h ∈ Icc 1 H, ((2 * h * Eadd : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
      rw [← sum_sub_distrib]
      exact hsum_h h
    refine hsum1.trans ?_
    have hgauss : ∀ M : ℕ, ∑ h ∈ Icc 1 M, 2 * h = M * (M + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
        ring
    have heq : ∑ h ∈ Icc 1 H, ((2 * h * Eadd : ℕ) : ℝ) = ((H * (H + 1) * Eadd : ℕ) : ℝ) := by
      norm_cast
      rw [← sum_mul, hgauss H]
    exact heq.le
  -- Step 2: ‖T‖^2 ≤ A.card * (H * p + H^2 * √p)
  have hG_sq : ∑ x : ZMod p, ‖G x‖ ^ 2 ≤ (H : ℝ) * (p : ℝ) + (H : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
    have hreal : (∑ x : ZMod p, ‖G x‖ ^ 2) =
        ∑ h1 ∈ Icc 1 H, ∑ h2 ∈ Icc 1 H,
          (∑ x : ZMod p, ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3))).re := by
      have hc : ((∑ x : ZMod p, ‖G x‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ Icc 1 H, ∑ h2 ∈ Icc 1 H,
            ∑ x : ZMod p, ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) := by
        calc
          ((∑ x : ZMod p, ‖G x‖ ^ 2 : ℝ) : ℂ)
            = ∑ x : ZMod p, G x * star (G x) := by
                push_cast
                apply sum_congr rfl; intro x _
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                norm_cast
          _ = ∑ x : ZMod p, ∑ h2 ∈ Icc 1 H, ∑ h1 ∈ Icc 1 H,
                ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) := by
                apply sum_congr rfl; intro x _
                simp only [G, star_sum, sum_mul, mul_sum, ← ep_neg]
                apply sum_congr rfl; intro h2 _
                apply sum_congr rfl; intro h1 _
                rw [← ep_add]; congr 1; ring
          _ = ∑ h1 ∈ Icc 1 H, ∑ h2 ∈ Icc 1 H,
                ∑ x : ZMod p, ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) := by
                calc
                  (∑ x : ZMod p, ∑ h2 ∈ Icc 1 H, ∑ h1 ∈ Icc 1 H,
                      ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)))
                    = ∑ h2 ∈ Icc 1 H, ∑ x : ZMod p, ∑ h1 ∈ Icc 1 H,
                        ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) := sum_comm
                  _ = ∑ h2 ∈ Icc 1 H, ∑ h1 ∈ Icc 1 H, ∑ x : ZMod p,
                        ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) := by
                        apply sum_congr rfl; intro h2 _; exact sum_comm
                  _ = _ := sum_comm
      have := congrArg Complex.re hc
      simp only [Complex.ofReal_re, Complex.re_sum] at this
      simpa only [Complex.re_sum] using this
    rw [hreal]
    have hpair (h1 : ℕ) (hh1 : h1 ∈ Icc 1 H) (h2 : ℕ) (hh2 : h2 ∈ Icc 1 H) :
        (∑ x : ZMod p, ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3))).re ≤
          if h1 = h2 then (p : ℝ) else Real.sqrt (p : ℝ) := by
      by_cases heq : h1 = h2
      · simp [heq, ep_zero]
      · rw [if_neg heq]
        refine (Complex.re_le_norm _).trans ?_
        have hdecomp (x : ZMod p) :
            ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3)) =
              ep p (ξ * ((h1 : ZMod p) ^ 3 - (h2 : ZMod p) ^ 3)) *
                ep p ((3 * ξ * ((h1 : ZMod p) - (h2 : ZMod p))) * x ^ 2 +
                 (3 * ξ * ((h1 : ZMod p) ^ 2 - (h2 : ZMod p) ^ 2)) * x) := by
          rw [← ep_add]; congr 1; ring
        simp_rw [hdecomp, ← mul_sum, norm_mul, norm_ep, one_mul]
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h3
          have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
          have := Nat.le_of_dvd (by decide) hdvd
          omega
        have hdiff_ne : (h1 : ZMod p) - (h2 : ZMod p) ≠ 0 := by
          intro hz
          have heq_z : (h1 : ZMod p) = (h2 : ZMod p) := sub_eq_zero.mp hz
          simp only [mem_Icc] at hh1 hh2
          have := congrArg ZMod.val heq_z
          by_cases h1p : h1 = p
          · have h2lt : h2 < p := by omega
            simp [h1p, ZMod.val_natCast_of_lt h2lt] at this
            omega
          · by_cases h2p : h2 = p
            · have h1lt : h1 < p := by omega
              simp [h2p, ZMod.val_natCast_of_lt h1lt] at this
              omega
            · rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
              exact heq this
        have ha_ne : 3 * ξ * ((h1 : ZMod p) - (h2 : ZMod p)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero h3ne hξ) hdiff_ne
        have hsq := quad_gauss_norm_sq (by omega : p ≠ 2)
          (3 * ξ * ((h1 : ZMod p) - (h2 : ZMod p)))
          (3 * ξ * ((h1 : ZMod p) ^ 2 - (h2 : ZMod p) ^ 2)) ha_ne
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    calc
      (∑ h1 ∈ Icc 1 H, ∑ h2 ∈ Icc 1 H,
          (∑ x : ZMod p, ep p (ξ * ((x + (h1 : ZMod p)) ^ 3 - (x + (h2 : ZMod p)) ^ 3))).re)
        ≤ ∑ h1 ∈ Icc 1 H, ∑ h2 ∈ Icc 1 H,
            (if h1 = h2 then (p : ℝ) else Real.sqrt (p : ℝ)) :=
          sum_le_sum fun h1 hh1 => sum_le_sum fun h2 hh2 => hpair h1 hh1 h2 hh2
      _ ≤ ∑ h1 ∈ Icc 1 H, ((p : ℝ) + (H : ℝ) * Real.sqrt (p : ℝ)) := by
          apply sum_le_sum; intro h1 hh1
          calc
            (∑ h2 ∈ Icc 1 H, if h1 = h2 then (p : ℝ) else Real.sqrt (p : ℝ))
              ≤ ∑ h2 ∈ Icc 1 H, ((if h1 = h2 then (p : ℝ) else 0) + Real.sqrt (p : ℝ)) := by
                  apply sum_le_sum; intro h2 _
                  split_ifs <;> linarith [Real.sqrt_nonneg (p : ℝ)]
            _ = (p : ℝ) + (H : ℝ) * Real.sqrt (p : ℝ) := by
                  simp [sum_add_distrib, hh1]
      _ = (H : ℝ) * (p : ℝ) + (H : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
          simp; ring
  have hT_sq : ‖T‖ ^ 2 ≤ (A.card : ℝ) * ((H : ℝ) * (p : ℝ) + (H : ℝ) ^ 2 * Real.sqrt (p : ℝ)) := by
    have hcs : (∑ x ∈ A, ‖G x‖) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, ‖G x‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => ‖G x‖)
    have h1 : ‖T‖ ^ 2 ≤ (∑ x ∈ A, ‖G x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg T) (norm_sum_le _ _) 2
    have h2 : ∑ x ∈ A, ‖G x‖ ^ 2 ≤ ∑ x : ZMod p, ‖G x‖ ^ 2 :=
      sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (h2.trans hG_sq) (Nat.cast_nonneg _)))
  have hT_le : ‖T‖ ≤ (H : ℝ) * Real.sqrt ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ))) := by
    have hsq_le : ‖T‖ ^ 2 ≤
        (H : ℝ) ^ 2 * ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ))) := by
      calc
        ‖T‖ ^ 2 ≤ (A.card : ℝ) * ((H : ℝ) * (p : ℝ) + (H : ℝ) ^ 2 * Real.sqrt (p : ℝ)) := hT_sq
        _ = (H : ℝ) ^ 2 * ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ))) := by
            field_simp [hH_pos.ne']
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg T), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hH_pos.le] at this
  have hHS_le : (H : ℝ) * ‖S‖ ≤ ‖(H : ℂ) * S - T‖ + ‖T‖ := by
    have htri : ‖(H : ℂ) * S‖ ≤ ‖(H : ℂ) * S - T‖ + ‖T‖ := by
      simpa using norm_add_le ((H : ℂ) * S - T) T
    simpa [norm_mul, Complex.norm_natCast] using htri
  have hfinal : (H : ℝ) * ‖S‖ ≤
      (H : ℝ) * ((((H + 1) * Eadd : ℕ) : ℝ) +
        Real.sqrt ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ)))) := by
    have hcast : ((H * (H + 1) * Eadd : ℕ) : ℝ) = (H : ℝ) * (((H + 1) * Eadd : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  exact le_of_mul_le_mul_left hfinal hH_pos

/-! Part 4: Fourier low-boundary bound -/

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, (1 / (k : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hrec := ih (by omega)
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkp_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hkp_pos)
        rw [Real.log_div hk_pos.ne' hkp_pos.ne'] at hlog
        have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hkp_pos.ne']; ring
        linarith
      linarith

private lemma two_mul_le_sin_pi_mul (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
  have heq : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
  linarith

private lemma fourier_cube_inter {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (p : ℂ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℂ) =
      ∑ ξ : ZMod p, (∑ y ∈ A, ep p (-ξ * y)) * (∑ x ∈ A, ep p (ξ * x ^ 3)) := by
  symm
  calc
    ∑ ξ : ZMod p, (∑ y ∈ A, ep p (-ξ * y)) * (∑ x ∈ A, ep p (ξ * x ^ 3))
      = ∑ y ∈ A, ∑ x ∈ A, ∑ ξ : ZMod p, ep p ((x ^ 3 - y) * ξ) := by
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [sum_comm]
          apply sum_congr rfl; intro x _
          apply sum_congr rfl; intro ξ _
          rw [← ep_add]; congr 1; ring
    _ = ∑ y ∈ A, ∑ x ∈ A, (if x ^ 3 - y = 0 then (p : ℂ) else 0) := by
          apply sum_congr rfl; intro y _
          apply sum_congr rfl; intro x _
          exact sum_ep_mul (x ^ 3 - y)
    _ = ∑ x ∈ A, ∑ y ∈ A, (if y = x ^ 3 then (p : ℂ) else 0) := by
          rw [sum_comm]
          apply sum_congr rfl; intro x _
          apply sum_congr rfl; intro y _
          by_cases h : y = x ^ 3
          · simp [h]
          · have : x ^ 3 - y ≠ 0 := fun hz => h (sub_eq_zero.mp hz).symm
            simp [h, this]
    _ = ∑ x ∈ A, (if x ^ 3 ∈ A then (p : ℂ) else 0) := by
          apply sum_congr rfl; intro x _
          simp
    _ = (p : ℂ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℂ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private lemma fourier_l1_bound {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (A : Finset (ZMod p)) :
    (∑ ξ ∈ univ.erase (0 : ZMod p), ‖∑ y ∈ A, ep p (-ξ * y)‖) ≤
      (((A.image (· + 1)) \ A).card : ℝ) * (p : ℝ) * (1 + Real.log (p : ℝ)) := by
  let Eadd := ((A.image (· + 1)) \ A).card
  have hpt (ξ : ZMod p) (hξ : ξ ≠ 0) :
      ‖ep p ξ - 1‖ * ‖∑ y ∈ A, ep p (-ξ * y)‖ ≤ 2 * (Eadd : ℝ) := by
    have hshift : (ep p ξ - 1) * (∑ y ∈ A, ep p (-ξ * y)) =
        ∑ y : ZMod p, ((if y + 1 ∈ A then (1 : ℂ) else 0) - (if y ∈ A then 1 else 0)) *
          ep p (-ξ * y) := by
      have h1 : ep p ξ * ∑ y ∈ A, ep p (-ξ * y) =
          ∑ y : ZMod p, (if y + 1 ∈ A then (1 : ℂ) else 0) * ep p (-ξ * y) := by
        have hcomp := Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
          (fun z => (if z ∈ A then (1 : ℂ) else 0) * ep p (ξ + (-ξ * z)))
        simp only [Equiv.coe_addRight] at hcomp
        rw [mul_sum, show (∑ y ∈ A, ep p ξ * ep p (-ξ * y)) =
            ∑ z : ZMod p, (if z ∈ A then (1 : ℂ) else 0) * ep p (ξ + (-ξ * z)) by
          simp [ep_add]]
        rw [← hcomp]
        apply sum_congr rfl; intro y _
        congr 2; ring
      have h2 : ∑ y ∈ A, ep p (-ξ * y) =
          ∑ y : ZMod p, (if y ∈ A then (1 : ℂ) else 0) * ep p (-ξ * y) := by
        simp
      rw [sub_mul, one_mul, h1, h2, ← sum_sub_distrib]
      apply sum_congr rfl; intro y _; ring
    rw [← norm_mul, hshift]
    refine (norm_sum_le _ _).trans ?_
    have hbd (y : ZMod p) :
        ‖((if y + 1 ∈ A then (1 : ℂ) else 0) - (if y ∈ A then 1 else 0)) * ep p (-ξ * y)‖ =
        if (y + 1 ∈ A) ≠ (y ∈ A) then (1 : ℝ) else 0 := by
      rw [norm_mul, norm_ep, mul_one]
      by_cases h1 : y + 1 ∈ A <;> by_cases h2 : y ∈ A <;> simp [h1, h2]
    simp_rw [hbd, sum_boole]
    have hsh := card_shift_symmDiff_le A 1
    rw [Nat.cast_one] at hsh
    exact_mod_cast hsh
  have hbound_k (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ (p - 1) / 2) :
      ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ ≤ (Eadd : ℝ) * (p : ℝ) / (2 * (k : ℝ)) := by
    have hk_lt : k < p := by omega
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro hz
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_zero] at this
      omega
    have h := hpt (k : ZMod p) hk_ne
    rw [norm_ep_sub_one, ZMod.val_natCast_of_lt hk_lt] at h
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hsin := two_mul_le_sin_pi_mul ((k : ℝ) / (p : ℝ)) (by positivity)
      (by
        rw [div_le_iff₀ hp_pos]
        have : 2 * k ≤ p := by omega
        have : 2 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
        linarith)
    have hsin_eq : Real.pi * ((k : ℝ) / (p : ℝ)) = Real.pi * (k : ℝ) / (p : ℝ) := by ring
    rw [hsin_eq] at hsin
    have hprod : 4 * (k : ℝ) / (p : ℝ) * ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ ≤ 2 * (Eadd : ℝ) := by
      have : 2 * (2 * ((k : ℝ) / (p : ℝ))) ≤ 2 * Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by linarith
      calc
        4 * (k : ℝ) / (p : ℝ) * ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖
          = 2 * (2 * ((k : ℝ) / (p : ℝ))) * ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ := by ring
        _ ≤ 2 * Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) *
              ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ 2 * (Eadd : ℝ) := h
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right hprod hp_pos.le
    have hsimp : 4 * (k : ℝ) / (p : ℝ) * ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ * (p : ℝ) =
        2 * (‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ * (2 * (k : ℝ))) := by
      field_simp [hp_pos.ne']; ring
    linarith
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hpair_sum :
      (∑ ξ ∈ univ.erase (0 : ZMod p), ‖∑ y ∈ A, ep p (-ξ * y)‖) =
        ∑ k ∈ Icc 1 ((p - 1) / 2),
          (‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ + ‖∑ y ∈ A, ep p (-(-((k : ZMod p))) * y)‖) := by
    let Pos := (Icc 1 ((p - 1) / 2)).image (fun k : ℕ => (k : ZMod p))
    let Neg := (Icc 1 ((p - 1) / 2)).image (fun k : ℕ => -((k : ZMod p)))
    have hdisj : Disjoint Pos Neg := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [Pos, Neg, mem_image, mem_Icc] at hx1 hx2
      obtain ⟨k1, ⟨hk1a, hk1b⟩, rfl⟩ := hx1
      obtain ⟨k2, ⟨hk2a, hk2b⟩, heq⟩ := hx2
      have hsum0 : ((k1 + k2 : ℕ) : ZMod p) = 0 := by
        push_cast; linear_combination -heq
      have := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    have hunion : univ.erase (0 : ZMod p) = Pos ∪ Neg := by
      ext x
      simp only [mem_erase, mem_univ, and_true, mem_union, Pos, Neg, mem_image, mem_Icc]
      constructor
      · intro hx
        have hpos_v : 1 ≤ x.val := Nat.one_le_iff_ne_zero.mpr (fun h => hx (zmod_eq_zero_of_val h))
        have hlt_v : x.val < p := ZMod.val_lt x
        by_cases hle : x.val ≤ (p - 1) / 2
        · exact Or.inl ⟨x.val, ⟨hpos_v, hle⟩, by simp⟩
        · refine Or.inr ⟨p - x.val, ⟨by omega, by omega⟩, ?_⟩
          have : ((p - x.val : ℕ) : ZMod p) = -x := by
            rw [Nat.cast_sub hlt_v.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          simp [this]
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
        · intro hz
          have := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
        · intro hz
          have := congrArg ZMod.val (neg_eq_zero.mp hz)
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
    have hinjP : Set.InjOn (fun k : ℕ => (k : ZMod p)) (Icc 1 ((p - 1) / 2) : Set ℕ) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    have hinjN : Set.InjOn (fun k : ℕ => -((k : ZMod p))) (Icc 1 ((p - 1) / 2) : Set ℕ) := by
      intro a ha b hb hab
      exact hinjP ha hb (neg_injective hab)
    rw [hunion, sum_union hdisj, sum_image hinjP, sum_image hinjN, ← sum_add_distrib]
  have hneg_norm (ξ : ZMod p) :
      ‖∑ y ∈ A, ep p (-(-ξ) * y)‖ = ‖∑ y ∈ A, ep p (-ξ * y)‖ := by
    have hconj : star (∑ y ∈ A, ep p (-ξ * y)) = ∑ y ∈ A, ep p (-(-ξ) * y) := by
      simp only [star_sum, ← ep_neg]
      apply sum_congr rfl; intro y _; congr 1; ring
    rw [← hconj, norm_star]
  rw [hpair_sum]
  calc
    (∑ k ∈ Icc 1 ((p - 1) / 2),
        (‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ + ‖∑ y ∈ A, ep p (-(-((k : ZMod p))) * y)‖))
      = ∑ k ∈ Icc 1 ((p - 1) / 2), 2 * ‖∑ y ∈ A, ep p (-((k : ZMod p)) * y)‖ := by
          apply sum_congr rfl; intro k _; rw [hneg_norm]; ring
    _ ≤ ∑ k ∈ Icc 1 ((p - 1) / 2), 2 * ((Eadd : ℝ) * (p : ℝ) / (2 * (k : ℝ))) :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (hbound_k k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) (by positivity)
    _ = (Eadd : ℝ) * (p : ℝ) * ∑ k ∈ Icc 1 ((p - 1) / 2), (1 / (k : ℝ)) := by
          rw [mul_sum]
          apply sum_congr rfl; intro k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          field_simp [hk_pos.ne']
    _ ≤ (Eadd : ℝ) * (p : ℝ) * (1 + Real.log (((p - 1) / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _ (by omega)) (by positivity)
    _ ≤ (Eadd : ℝ) * (p : ℝ) * (1 + Real.log (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlog_le : Real.log (((p - 1) / 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
          linarith

private lemma cube_exp_sum_sqrt_p {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (A : Finset (ZMod p)) (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖∑ x ∈ A, ep p (ξ * x ^ 3)‖ ≤
      (101 / 100 : ℝ) * Real.sqrt (p : ℝ) * (((A.image (· + 1)) \ A).card : ℝ) +
        Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ)) := by
  let H := Nat.sqrt p
  have hsqrt_le : H * H ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ H := Nat.le_sqrt.mpr (by omega)
  have hsqrt_gt : p < (H + 1) * (H + 1) := Nat.lt_succ_sqrt p
  have hH_le_p : H ≤ p := by nlinarith
  have hbound := cube_exp_sum_bound (by omega) A ξ hξ H (by omega) hH_le_p
  have hHr : (H : ℝ) ≤ Real.sqrt (p : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (H : ℝ) * (H : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsqrt_le
    linarith
  have hH_gt : Real.sqrt (p : ℝ) ≤ (H : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (p : ℝ) ≤ ((H : ℝ) + 1) * ((H : ℝ) + 1) := by exact_mod_cast hsqrt_gt.le
    linarith
  have hH_ge_r : (10 ^ 10 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsqrt_ge
  have h1 : (((H + 1) * ((A.image (· + 1)) \ A).card : ℕ) : ℝ) ≤
      (101 / 100 : ℝ) * Real.sqrt (p : ℝ) * (((A.image (· + 1)) \ A).card : ℝ) := by
    push_cast
    have hcoeff : (H : ℝ) + 1 ≤ (101 / 100 : ℝ) * Real.sqrt (p : ℝ) := by
      have : (1 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  have h2 : (p : ℝ) / (H : ℝ) ≤ (101 / 100 : ℝ) * Real.sqrt (p : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have hsp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have : (1 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith
    have : Real.sqrt (p : ℝ) ≤ (101 / 100 : ℝ) * (H : ℝ) := by linarith
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have h3 : Real.sqrt ((A.card : ℝ) * ((p : ℝ) / (H : ℝ) + Real.sqrt (p : ℝ))) ≤
      Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

private lemma fourier_low_boundary_bound {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (hp3 : p % 3 = 2) (A : Finset (ZMod p)) (hhalf : 2 * A.card ≤ p)
    (hlow : 64 * (((A.image (· + 1)) \ A).card : ℝ) ^ 2 *
      (1 + Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) ≤ (A.card : ℝ)) :
    (A.card : ℝ) ≤ 4 * ((((A.image (· + 1)) \ A).card : ℝ) +
      (((A.image (· ^ 3)) \ A).card : ℝ)) := by
  let Eadd : ℝ := (((A.image (· + 1)) \ A).card : ℝ)
  let Ecube : ℝ := (((A.image (· ^ 3)) \ A).card : ℝ)
  let M : ℝ := 1 + Real.log (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hM_ge : (1 : ℝ) ≤ M := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  have hsp_ge : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast (by omega : 1 ≤ p)
  have hf := congrArg Complex.re (fourier_cube_inter A)
  rw [show ((p : ℂ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℂ)).re =
      (p : ℝ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℝ) by
    norm_cast] at hf
  rw [show (∑ ξ : ZMod p, (∑ y ∈ A, ep p (-ξ * y)) * (∑ x ∈ A, ep p (ξ * x ^ 3))) =
      ((A.card : ℂ) * (A.card : ℂ)) +
        ∑ ξ ∈ univ.erase (0 : ZMod p),
          (∑ y ∈ A, ep p (-ξ * y)) * (∑ x ∈ A, ep p (ξ * x ^ 3)) by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    simp [ep_zero]] at hf
  have hmain_le : (p : ℝ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℝ) ≤
      (A.card : ℝ) ^ 2 +
        ∑ ξ ∈ univ.erase (0 : ZMod p),
          ‖∑ y ∈ A, ep p (-ξ * y)‖ * ‖∑ x ∈ A, ep p (ξ * x ^ 3)‖ := by
    rw [hf, Complex.add_re]
    have h1 : ((A.card : ℂ) * (A.card : ℂ)).re = (A.card : ℝ) ^ 2 := by norm_cast; ring
    rw [h1]
    have htail : (∑ ξ ∈ univ.erase (0 : ZMod p),
        (∑ y ∈ A, ep p (-ξ * y)) * (∑ x ∈ A, ep p (ξ * x ^ 3))).re ≤
        ∑ ξ ∈ univ.erase (0 : ZMod p),
          ‖∑ y ∈ A, ep p (-ξ * y)‖ * ‖∑ x ∈ A, ep p (ξ * x ^ 3)‖ := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      apply sum_le_sum; intro ξ _; rw [norm_mul]
    linarith
  let Smax : ℝ := (101 / 100 : ℝ) * Real.sqrt (p : ℝ) * Eadd +
      Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ))
  have herr_le :
      (∑ ξ ∈ univ.erase (0 : ZMod p),
        ‖∑ y ∈ A, ep p (-ξ * y)‖ * ‖∑ x ∈ A, ep p (ξ * x ^ 3)‖) ≤
      (p : ℝ) * (Eadd * M * Smax) := by
    calc
      _ ≤ ∑ ξ ∈ univ.erase (0 : ZMod p), ‖∑ y ∈ A, ep p (-ξ * y)‖ * Smax :=
          sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_left
            (cube_exp_sum_sqrt_p hp A ξ (mem_erase.mp hξ).1) (norm_nonneg _)
      _ = (∑ ξ ∈ univ.erase (0 : ZMod p), ‖∑ y ∈ A, ep p (-ξ * y)‖) * Smax :=
          (sum_mul _ _ _).symm
      _ ≤ (Eadd * (p : ℝ) * M) * Smax :=
          mul_le_mul_of_nonneg_right (fourier_l1_bound (by omega) A) (by positivity)
      _ = (p : ℝ) * (Eadd * M * Smax) := by ring
  have hprod_le : Eadd * M * Smax ≤ (1 / 4 : ℝ) * (A.card : ℝ) := by
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have ht1 : Eadd * M * ((101 / 100 : ℝ) * Real.sqrt (p : ℝ) * Eadd) ≤
        (101 / 6400 : ℝ) * (A.card : ℝ) := by
      have hM_sq : M ≤ M ^ 2 := by nlinarith
      have hcoef_nn : 0 ≤ Eadd ^ 2 * Real.sqrt (p : ℝ) := by positivity
      have : Eadd ^ 2 * M * Real.sqrt (p : ℝ) ≤ Eadd ^ 2 * M ^ 2 * Real.sqrt (p : ℝ) := by
        nlinarith
      nlinarith
    have ht2 : Eadd * M * Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ)) ≤
        (1 / 5 : ℝ) * (A.card : ℝ) := by
      have hsq_lhs : (Eadd * M * Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ))) ^ 2 ≤
          ((1 / 5 : ℝ) * (A.card : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : Eadd ^ 2 * M ^ 2 * Real.sqrt (p : ℝ) ≤ (1 / 64 : ℝ) * (A.card : ℝ) := by linarith
        nlinarith
      exact le_of_sq_le_sq hsq_lhs (by positivity)
    calc
      Eadd * M * Smax = Eadd * M * ((101 / 100 : ℝ) * Real.sqrt (p : ℝ) * Eadd) +
          Eadd * M * Real.sqrt ((201 / 100 : ℝ) * (A.card : ℝ) * Real.sqrt (p : ℝ)) := by
        simp only [Smax]; ring
      _ ≤ (101 / 6400 : ℝ) * (A.card : ℝ) + (1 / 5 : ℝ) * (A.card : ℝ) := add_le_add ht1 ht2
      _ ≤ (1 / 4 : ℝ) * (A.card : ℝ) := by linarith
  have hinter_le : ((A.filter (fun x => x ^ 3 ∈ A)).card : ℝ) ≤ (3 / 4 : ℝ) * (A.card : ℝ) := by
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hhalf_r : (A.card : ℝ) ^ 2 ≤ (p : ℝ) * ((1 / 2 : ℝ) * (A.card : ℝ)) := by
      have : 2 * (A.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hhalf
      nlinarith
    have : (p : ℝ) * ((A.filter (fun x => x ^ 3 ∈ A)).card : ℝ) ≤
        (p : ℝ) * ((3 / 4 : ℝ) * (A.card : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hp_pos
  have hEcube_eq : Ecube + ((A.filter (fun x => x ^ 3 ∈ A)).card : ℝ) = (A.card : ℝ) := by
    have hnat := card_sdiff_image_add_filter A (· ^ 3) (OMA.R_mo_168426_R1.cubePerm hp3)
    dsimp only [Ecube]
    exact_mod_cast hnat
  linarith [show 0 ≤ Eadd by positivity]

/-! Part 5: Single symmetric cyclic intervals (`E_add = 1`) -/

private lemma ep_re_ge_seven_tenths {p : ℕ} [Fact p.Prime] (z : ZMod p)
    (M j : ℕ) (hj : j < M) (hsmall : 8 * (M * min z.val (-z).val) ≤ p) :
    (7 / 10 : ℝ) ≤ (ep p ((j : ZMod p) * z)).re := by
  let d := min z.val (-z).val
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcos : (ep p ((j : ZMod p) * z)).re =
      Real.cos (2 * Real.pi * ((j * d : ℕ) : ℝ) / (p : ℝ)) := by
    rcases min_cases z.val (-z).val with ⟨hd, _⟩ | ⟨hd, _⟩
    · have hz : z = (d : ZMod p) := by simp [d, hd]
      rw [hz, ← Nat.cast_mul, ep_natCast, Complex.exp_ofReal_mul_I_re]
    · have hz : z = -((d : ZMod p)) := by simp [d, hd]
      rw [hz, mul_neg, ← Nat.cast_mul, ep_neg, Complex.star_def, Complex.conj_re,
        ep_natCast, Complex.exp_ofReal_mul_I_re]
  rw [hcos]
  have harg_nn : 0 ≤ 2 * Real.pi * ((j * d : ℕ) : ℝ) / (p : ℝ) := by positivity
  have harg_le : 2 * Real.pi * ((j * d : ℕ) : ℝ) / (p : ℝ) ≤ Real.pi / 4 := by
    have hjd : 8 * (j * d) ≤ p :=
      (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right d hj.le)).trans hsmall
    have hjd_r : 8 * ((j * d : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hjd
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [Real.pi_pos]
  have hmono : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * ((j * d : ℕ) : ℝ) / (p : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨harg_nn, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
  rw [Real.cos_pi_div_four] at hmono
  have h710 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
  exact h710.trans hmono

private lemma single_interval_large_bound {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (hp3 : p % 3 = 2) (a : ZMod p) (L : ℕ) (hL_lo : 200 * Nat.sqrt p ≤ L) (hL_hi : 100 * L ≤ p) :
    let I := (range L).image (fun k : ℕ => a + (k : ZMod p))
    (I.card : ℝ) ≤ 2 * (((I.image (· ^ 3)) \ I).card : ℝ) := by
  intro I
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  have hsqrt_gt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hL_pos : 1 ≤ L := by omega
  have hI_inj : Set.InjOn (fun k : ℕ => a + (k : ZMod p)) (range L : Set ℕ) := by
    intro j hj k hk hjk
    have heq := add_left_cancel hjk
    simp only [mem_coe, mem_range] at hj hk
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hI_card : I.card = L := by rw [card_image_of_injOn hI_inj, card_range]
  have hEadd_I : ((I.image (· + 1)) \ I).card ≤ 1 := by
    have hsub : (I.image (· + 1)) \ I ⊆ {a + (L : ZMod p)} := by
      intro y hy
      simp only [I, mem_sdiff, mem_image, mem_range, not_exists, not_and] at hy
      obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hy.1
      by_cases hlast : k + 1 = L
      · simp only [mem_singleton]
        rw [← hlast]; push_cast; ring
      · exfalso
        exact hy.2 (k + 1) (by omega) (by push_cast; ring)
    exact (card_le_card hsub).trans (by simp)
  let M : ℕ := p / (4 * L)
  have hM_ge : 25 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hM_le : 4 * M * L ≤ p := by
    have h1 := Nat.div_mul_le_self p (4 * L)
    calc 4 * M * L = (p / (4 * L)) * (4 * L) := by simp only [M]; ring
      _ ≤ p := h1
  have hM_lb : p ≤ (M + 1) * (4 * L) := by
    have h1 := Nat.lt_div_mul_add (a := p) (b := 4 * L) (by omega)
    calc p ≤ (p / (4 * L)) * (4 * L) + 4 * L := h1.le
      _ = (M + 1) * (4 * L) := by simp only [M]; ring
  have hM_lt_p : M < p := by
    have : M * 4 ≤ 4 * M * L := by
      calc M * 4 = 4 * M * 1 := by ring
        _ ≤ 4 * M * L := Nat.mul_le_mul_left (4 * M) hL_pos
    omega
  let c : ZMod p := a + ((L / 2 : ℕ) : ZMod p)
  let Φ (z : ZMod p) : ℝ := (1 / (M : ℝ)) * ‖∑ j ∈ range M, ep p ((j : ZMod p) * z)‖ ^ 2
  have hΦ_nn (z : ZMod p) : 0 ≤ Φ z := by positivity
  have hΦ_ge (y : ZMod p) (hy : y ∈ I) : (49 / 100 : ℝ) * (M : ℝ) ≤ Φ (y - c) := by
    simp only [I, mem_image, mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have h8 : ∀ j ∈ range M, (7 / 10 : ℝ) ≤ (ep p ((j : ZMod p) * (a + (k : ZMod p) - c))).re := by
      intro j hj
      have hjlt := mem_range.mp hj
      have hd : min (a + (k : ZMod p) - c).val (-(a + (k : ZMod p) - c)).val ≤ L / 2 := by
        by_cases hge : L / 2 ≤ k
        · have heq : a + (k : ZMod p) - c = ((k - L / 2 : ℕ) : ZMod p) := by
            simp only [c]; rw [Nat.cast_sub hge]; ring
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          exact (min_le_left _ _).trans (by omega)
        · have heq : -(a + (k : ZMod p) - c) = ((L / 2 - k : ℕ) : ZMod p) := by
            simp only [c]; rw [Nat.cast_sub (by omega : k ≤ L / 2)]; ring
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          exact (min_le_right _ _).trans (by omega)
      exact ep_re_ge_seven_tenths _ M j hjlt
        ((Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left M hd)).trans
          (by
            have : 8 * (M * (L / 2)) ≤ 4 * M * L := by
              have h2 : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
              calc 8 * (M * (L / 2)) = 4 * M * (2 * (L / 2)) := by ring
                _ ≤ 4 * M * L := Nat.mul_le_mul_left (4 * M) h2
            exact this.trans hM_le))
    have hre : (7 / 10 : ℝ) * (M : ℝ) ≤ (∑ j ∈ range M, ep p ((j : ZMod p) * (a + (k : ZMod p) - c))).re := by
      rw [Complex.re_sum]
      calc
        (7 / 10 : ℝ) * (M : ℝ) = ∑ _j ∈ range M, (7 / 10 : ℝ) := by simp; ring
        _ ≤ _ := sum_le_sum h8
    have hnorm : (7 / 10 : ℝ) * (M : ℝ) ≤ ‖∑ j ∈ range M, ep p ((j : ZMod p) * (a + (k : ZMod p) - c))‖ :=
      hre.trans (Complex.re_le_norm _)
    have hsq : ((7 / 10 : ℝ) * (M : ℝ)) ^ 2 ≤
        ‖∑ j ∈ range M, ep p ((j : ZMod p) * (a + (k : ZMod p) - c))‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm 2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    unfold Φ
    calc
      (49 / 100 : ℝ) * (M : ℝ) = (1 / (M : ℝ)) * ((7 / 10 : ℝ) * (M : ℝ)) ^ 2 := by
        field_simp [hM_pos.ne']; ring
      _ ≤ (1 / (M : ℝ)) * ‖∑ j ∈ range M, ep p ((j : ZMod p) * (a + (k : ZMod p) - c))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hcount_le : ((I.filter (fun x => x ^ 3 ∈ I)).card : ℝ) ≤
      (21 / (10 * (M : ℝ))) * ∑ x ∈ I, Φ (x ^ 3 - c) := by
    rw [show ((I.filter (fun x => x ^ 3 ∈ I)).card : ℝ) =
        ∑ x ∈ I, if x ^ 3 ∈ I then (1 : ℝ) else 0 by simp]
    rw [mul_sum]
    apply sum_le_sum; intro x _
    by_cases h : x ^ 3 ∈ I
    · rw [if_pos h]
      have := hΦ_ge (x ^ 3) h
      have hcoef : (21 / (10 * (M : ℝ))) * ((49 / 100 : ℝ) * (M : ℝ)) = (1029 / 1000 : ℝ) := by
        field_simp [hM_pos.ne']; ring
      nlinarith
    · rw [if_neg h]; exact mul_nonneg (by positivity) (hΦ_nn _)
  -- Expand ∑ x ∈ I, Φ (x ^ 3 - c) into diagonal + off-diagonal exponential sums
  have hsum_Φ : ∑ x ∈ I, Φ (x ^ 3 - c) =
      (1 / (M : ℝ)) * ∑ j ∈ range M, ∑ k ∈ range M,
        (ep p (((k : ZMod p) - (j : ZMod p)) * c) *
          ∑ x ∈ I, ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3)).re := by
    have hc_eq : ((∑ x ∈ I, Φ (x ^ 3 - c) : ℝ) : ℂ) =
        (1 / (M : ℂ)) * ∑ j ∈ range M, ∑ k ∈ range M,
          ep p (((k : ZMod p) - (j : ZMod p)) * c) *
            ∑ x ∈ I, ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := by
      simp only [Φ, ← mul_sum]
      push_cast
      congr 1
      calc
        (∑ x ∈ I, (((‖∑ j ∈ range M, ep p ((j : ZMod p) * (x ^ 3 - c))‖ : ℝ) : ℂ) ^ 2))
          = ∑ x ∈ I, (∑ j ∈ range M, ep p ((j : ZMod p) * (x ^ 3 - c))) *
              star (∑ k ∈ range M, ep p ((k : ZMod p) * (x ^ 3 - c))) := by
              apply sum_congr rfl; intro x _
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              norm_cast
        _ = ∑ x ∈ I, ∑ k ∈ range M, ∑ j ∈ range M,
              ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := by
              apply sum_congr rfl; intro x _
              simp only [star_sum, sum_mul, mul_sum, ← ep_neg]
              apply sum_congr rfl; intro k _
              apply sum_congr rfl; intro j _
              rw [← ep_add, ← ep_add]; congr 1; ring
        _ = ∑ j ∈ range M, ∑ k ∈ range M,
              ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                ∑ x ∈ I, ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := by
              calc
                (∑ x ∈ I, ∑ k ∈ range M, ∑ j ∈ range M,
                    ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                      ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3))
                  = ∑ k ∈ range M, ∑ x ∈ I, ∑ j ∈ range M,
                      ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                        ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := sum_comm
                _ = ∑ k ∈ range M, ∑ j ∈ range M, ∑ x ∈ I,
                      ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                        ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := by
                      apply sum_congr rfl; intro k _; exact sum_comm
                _ = ∑ j ∈ range M, ∑ k ∈ range M, ∑ x ∈ I,
                      ep p (((k : ZMod p) - (j : ZMod p)) * c) *
                        ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3) := sum_comm
                _ = _ := by
                      apply sum_congr rfl; intro j _
                      apply sum_congr rfl; intro k _
                      rw [← mul_sum]
    have hre := congrArg Complex.re hc_eq
    rw [Complex.ofReal_re, show ((1 : ℂ) / (M : ℂ)) = ((1 / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul] at hre
    simpa only [Complex.re_sum] using hre
  let Smax : ℝ := (101 / 100 : ℝ) * Real.sqrt (p : ℝ) +
      Real.sqrt ((201 / 100 : ℝ) * (L : ℝ) * Real.sqrt (p : ℝ))
  have hΦ_ub : ∑ x ∈ I, Φ (x ^ 3 - c) ≤ (L : ℝ) + (M : ℝ) * Smax := by
    rw [hsum_Φ]
    have hpair (j k : ℕ) (hj : j ∈ range M) (hk : k ∈ range M) :
        (ep p (((k : ZMod p) - (j : ZMod p)) * c) *
          ∑ x ∈ I, ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3)).re ≤
          if j = k then (L : ℝ) else Smax := by
      by_cases hjk : j = k
      · simp [hjk, ep_zero, hI_card]
      · rw [if_neg hjk]
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_ep, one_mul]
        have hne : (j : ZMod p) - (k : ZMod p) ≠ 0 := by
          intro hz
          have heq := congrArg ZMod.val (sub_eq_zero.mp hz)
          rw [ZMod.val_natCast_of_lt (by have := mem_range.mp hj; omega),
              ZMod.val_natCast_of_lt (by have := mem_range.mp hk; omega)] at heq
          exact hjk heq
        have hb := cube_exp_sum_sqrt_p hp I ((j : ZMod p) - (k : ZMod p)) hne
        have hE1 : (((I.image (· + 1)) \ I).card : ℝ) ≤ 1 := by exact_mod_cast hEadd_I
        rw [hI_card] at hb
        calc
          _ ≤ (101 / 100 : ℝ) * Real.sqrt (p : ℝ) * (((I.image (· + 1)) \ I).card : ℝ) +
                Real.sqrt ((201 / 100 : ℝ) * (L : ℝ) * Real.sqrt (p : ℝ)) := hb
          _ ≤ Smax := by simp only [Smax]; nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hsum_le : (∑ j ∈ range M, ∑ k ∈ range M,
        (ep p (((k : ZMod p) - (j : ZMod p)) * c) *
          ∑ x ∈ I, ep p (((j : ZMod p) - (k : ZMod p)) * x ^ 3)).re) ≤
        (M : ℝ) * (L : ℝ) + (M : ℝ) ^ 2 * Smax := by
      calc
        _ ≤ ∑ j ∈ range M, ∑ k ∈ range M, (if j = k then (L : ℝ) else Smax) :=
            sum_le_sum fun j hj => sum_le_sum fun k hk => hpair j k hj hk
        _ ≤ ∑ j ∈ range M, ((L : ℝ) + (M : ℝ) * Smax) := by
            apply sum_le_sum; intro j hj
            calc
              (∑ k ∈ range M, if j = k then (L : ℝ) else Smax)
                ≤ ∑ k ∈ range M, ((if j = k then (L : ℝ) else 0) + Smax) := by
                    apply sum_le_sum; intro k _
                    split_ifs <;> linarith [show 0 ≤ Smax by positivity]
              _ = (L : ℝ) + (M : ℝ) * Smax := by simp [sum_add_distrib, hj]
        _ = (M : ℝ) * (L : ℝ) + (M : ℝ) ^ 2 * Smax := by simp; ring
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (M : ℝ))
    calc
      (1 / (M : ℝ)) * _ ≤ (1 / (M : ℝ)) * ((M : ℝ) * (L : ℝ) + (M : ℝ) ^ 2 * Smax) := this
      _ = (L : ℝ) + (M : ℝ) * Smax := by field_simp [hM_pos.ne']
  have hmain_term : (21 / (10 * (M : ℝ))) * (L : ℝ) ≤ (1 / 10 : ℝ) * (L : ℝ) := by
    have hM_ge_r : (25 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have hcoef : (21 / (10 * (M : ℝ))) ≤ (1 / 10 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  have herr_term : (21 / 10 : ℝ) * Smax ≤ (4 / 10 : ℝ) * (L : ℝ) := by
    have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
    have hsqrt_gt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
    have hsp_le_L : Real.sqrt (p : ℝ) ≤ (1 / 199 : ℝ) * (L : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ (Nat.sqrt p : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          have : (p : ℝ) ≤ ((Nat.sqrt p : ℝ) + 1) * ((Nat.sqrt p : ℝ) + 1) := by
            exact_mod_cast hsqrt_gt.le
          linarith⟩
      have h2 : (200 : ℝ) * (Nat.sqrt p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_lo
      have h3 : (10 ^ 10 : ℝ) ≤ (Nat.sqrt p : ℝ) := by exact_mod_cast hsqrt_ge
      linarith
    have hs1 : (101 / 100 : ℝ) * Real.sqrt (p : ℝ) ≤ (101 / 19900 : ℝ) * (L : ℝ) := by
      linarith
    have hs2 : Real.sqrt ((201 / 100 : ℝ) * (L : ℝ) * Real.sqrt (p : ℝ)) ≤
        (11 / 100 : ℝ) * (L : ℝ) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hcoef : (201 / 100 : ℝ) * Real.sqrt (p : ℝ) ≤ (121 / 10000 : ℝ) * (L : ℝ) := by
        linarith
      have hsq : (201 / 100 : ℝ) * (L : ℝ) * Real.sqrt (p : ℝ) ≤ ((11 / 100 : ℝ) * (L : ℝ)) ^ 2 := by
        calc
          (201 / 100 : ℝ) * (L : ℝ) * Real.sqrt (p : ℝ)
            = (L : ℝ) * ((201 / 100 : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ ≤ (L : ℝ) * ((121 / 10000 : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_left hcoef hL_nn
          _ = ((11 / 100 : ℝ) * (L : ℝ)) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    simp only [Smax]; linarith
  have hinter_ub : ((I.filter (fun x => x ^ 3 ∈ I)).card : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) := by
    calc
      ((I.filter (fun x => x ^ 3 ∈ I)).card : ℝ)
        ≤ (21 / (10 * (M : ℝ))) * ((L : ℝ) + (M : ℝ) * Smax) :=
          hcount_le.trans (mul_le_mul_of_nonneg_left hΦ_ub (by positivity))
      _ = (21 / (10 * (M : ℝ))) * (L : ℝ) + (21 / 10 : ℝ) * Smax := by
          field_simp [hM_pos.ne']
      _ ≤ (1 / 10 : ℝ) * (L : ℝ) + (4 / 10 : ℝ) * (L : ℝ) := add_le_add hmain_term herr_term
      _ = (1 / 2 : ℝ) * (L : ℝ) := by ring
  have hEcube_eq : ((I.image (· ^ 3)) \ I).card + (I.filter (fun x => x ^ 3 ∈ I)).card = I.card :=
    card_sdiff_image_add_filter I (· ^ 3) (OMA.R_mo_168426_R1.cubePerm hp3)
  rw [hI_card] at hEcube_eq ⊢
  have : (((I.image (· ^ 3)) \ I).card : ℝ) + ((I.filter (fun x => x ^ 3 ∈ I)).card : ℝ) = (L : ℝ) :=
    by exact_mod_cast hEcube_eq
  linarith

private lemma single_interval_decomp {p : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (A : Finset (ZMod p)) (hsym : ∀ x, -x ∈ A ↔ x ∈ A)
    (h1 : A.Nonempty) (hhalf : 2 * A.card ≤ p)
    (hE : ((A.image (· + 1)) \ A).card = 1) :
    ∃ a : ZMod p, A = (range A.card).image (fun k : ℕ => a + (k : ZMod p)) ∧
      ((0 ∈ A ∧ ∀ x ∈ A, min x.val (-x).val ≤ A.card / 2) ∨
       (0 ∉ A ∧ ∃ L : ℕ, A.card = 2 * L ∧
         A = (range (2 * L)).image (fun k : ℕ => (((p + 1) / 2 - L + k : ℕ) : ZMod p)))) := by
  have hstart_card : (A.filter (fun x => x - 1 ∉ A)).card = 1 := by
    rw [card_sdiff_add_inv, hE]
  obtain ⟨a, ha_eq⟩ := card_eq_one.mp hstart_card
  have ha_mem_f : a ∈ A.filter (fun x => x - 1 ∉ A) := by simp [ha_eq]
  have ha_mem : a ∈ A := (mem_filter.mp ha_mem_f).1
  have ha_pred : a - 1 ∉ A := (mem_filter.mp ha_mem_f).2
  have ha_uniq : ∀ x ∈ A, x - 1 ∉ A → x = a := by
    intro x hx hpx
    have : x ∈ A.filter (fun x => x - 1 ∉ A) := mem_filter.mpr ⟨hx, hpx⟩
    rw [ha_eq] at this
    exact mem_singleton.mp this
  have hex : ∃ k : ℕ, a + (k : ZMod p) ∉ A := by
    by_contra hall
    push Not at hall
    have hAu : A = univ := by
      ext y; simp only [mem_univ, iff_true]
      simpa using hall (y - a).val
    rw [hAu, card_univ, ZMod.card] at hhalf
    have hpos : 0 < p := (Fact.out : p.Prime).pos
    omega
  classical
  let r := Nat.find hex
  have hr_spec : a + (r : ZMod p) ∉ A := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    exact hr_spec (by simpa [hr0] using ha_mem)
  have hr_le_p : r ≤ p := by
    by_contra hgt
    have hall : ∀ k : ℕ, k < p → a + (k : ZMod p) ∈ A := by
      intro k hk
      by_contra hnk
      exact Nat.find_min hex (m := k) (by omega) hnk
    have hAu : A = univ := by
      ext y; simp only [mem_univ, iff_true]
      simpa using hall (y - a).val (ZMod.val_lt _)
    rw [hAu, card_univ, ZMod.card] at hhalf
    have hpos : 0 < p := (Fact.out : p.Prime).pos
    omega
  let I := (range r).image (fun k : ℕ => a + (k : ZMod p))
  have hI_sub : I ⊆ A := by
    intro y hy
    simp only [I, mem_image, mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    by_contra hny
    exact Nat.find_min hex hk hny
  have hAI : A = I := by
    by_contra hne
    have hdiff : (A \ I).Nonempty := by
      by_contra hempty
      exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hempty)) hI_sub)
    obtain ⟨y, hy⟩ := hdiff
    have hyA : y ∈ A := (mem_sdiff.mp hy).1
    have hyI : y ∉ I := (mem_sdiff.mp hy).2
    have hdist_ex : ∃ k : ℕ, r ≤ k ∧ a + (k : ZMod p) ∈ A := by
      refine ⟨(y - a).val, ?_, by simpa using hyA⟩
      by_contra hlt
      exact hyI (mem_image.mpr ⟨(y - a).val, mem_range.mpr (by omega), by simp⟩)
    let k0 := Nat.find hdist_ex
    have hk0_ge : r ≤ k0 := (Nat.find_spec hdist_ex).1
    have hk0_mem : a + (k0 : ZMod p) ∈ A := (Nat.find_spec hdist_ex).2
    have hk0_lt : k0 < p := by
      have hlt : (y - a).val < p := ZMod.val_lt _
      have hle : k0 ≤ (y - a).val := Nat.find_min' hdist_ex
        ⟨by
          by_contra hlt'
          exact hyI (mem_image.mpr ⟨(y - a).val, mem_range.mpr (by omega), by simp⟩),
          by simpa using hyA⟩
      omega
    have hk0_pred : a + (k0 : ZMod p) - 1 ∉ A := by
      have hk0_gt : r < k0 := by
        by_contra hle
        have heq : k0 = r := by omega
        exact hr_spec (heq ▸ hk0_mem)
      intro hmem
      have : a + ((k0 - 1 : ℕ) : ZMod p) = a + (k0 : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k0), Nat.cast_one]; ring
      exact Nat.find_min hdist_ex (m := k0 - 1) (by omega) ⟨by omega, this.symm ▸ hmem⟩
    have heq_a := ha_uniq _ hk0_mem hk0_pred
    have hval0 : (k0 : ZMod p) = 0 := by linear_combination heq_a
    have := congrArg ZMod.val hval0
    rw [ZMod.val_natCast_of_lt hk0_lt, ZMod.val_zero] at this
    omega
  have hr_eq : r = A.card := by
    have hinj : Set.InjOn (fun k : ℕ => a + (k : ZMod p)) (range r : Set ℕ) := by
      intro j hj k hk hjk
      have heq := add_left_cancel hjk
      simp only [mem_coe, mem_range] at hj hk
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    rw [hAI, card_image_of_injOn hinj, card_range]
  have hA_eq : A = (range A.card).image (fun k : ℕ => a + (k : ZMod p)) := by
    rw [← hr_eq]; exact hAI
  -- Symmetry determines a uniquely via the unique right endpoint of A
  have hright : ∀ x ∈ A, x + 1 ∉ A → x = a + ((A.card - 1 : ℕ) : ZMod p) := by
    intro x hx hnx
    rw [hA_eq] at hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    by_cases hlast : k = A.card - 1
    · simp [hlast]
    · exfalso
      apply hnx
      rw [hA_eq]
      exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), by push_cast; ring⟩
  have hneg_a : -a ∈ A := (hsym a).mpr ha_mem
  have hneg_a_succ : -a + 1 ∉ A := by
    intro hmem
    have : -(-a + 1) ∈ A := (hsym _).mpr hmem
    exact ha_pred (by simpa [sub_eq_add_neg, add_comm] using this)
  have h2a : 2 * a + ((A.card - 1 : ℕ) : ZMod p) = 0 := by
    have := hright (-a) hneg_a hneg_a_succ
    linear_combination -this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hdvd
    have hge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  refine ⟨a, hA_eq, ?_⟩
  by_cases h0 : (0 : ZMod p) ∈ A
  · left
    refine ⟨h0, ?_⟩
    rw [hA_eq] at h0
    simp only [mem_image, mem_range] at h0
    obtain ⟨k, hk, hk0⟩ := h0
    have h2k : ((2 * k : ℕ) : ZMod p) = ((A.card - 1 : ℕ) : ZMod p) := by
      push_cast; linear_combination 2 * hk0 - h2a
    have h2k_nat : 2 * k = A.card - 1 := by
      have := congrArg ZMod.val h2k
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    have hk_eq : k = A.card / 2 := by omega
    intro x hx
    rw [hA_eq] at hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    by_cases hge : k ≤ j
    · have heq : a + (j : ZMod p) = ((j - k : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hge]; linear_combination hk0
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
    · have heq : -(a + (j : ZMod p)) = ((k - j : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (by omega : j ≤ k)]; linear_combination -hk0
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
      exact (min_le_right _ _).trans (by omega)
  · right
    refine ⟨h0, ?_⟩
    have hpos_card : 1 ≤ A.card := card_pos.mpr h1
    have heven : A.card % 2 = 0 := by
      by_contra hodd
      let K := A.card / 2
      have hcard_eq : A.card - 1 = 2 * K := by omega
      rw [hcard_eq] at h2a
      have ha_eq' : a = -((K : ZMod p)) := by
        have : (2 : ZMod p) * (a + (K : ZMod p)) = 0 := by push_cast at h2a; linear_combination h2a
        have := (mul_eq_zero.mp this).resolve_left h2ne
        linear_combination this
      apply h0
      rw [hA_eq]
      exact mem_image.mpr ⟨K, mem_range.mpr (by omega), by simp [ha_eq']⟩
    let L := A.card / 2
    have hcard_eq : A.card = 2 * L := by omega
    have hL_ge : 1 ≤ L := by omega
    have h2L_lt : 2 * L ≤ p := by omega
    have ha_val : a = (((p + 1) / 2 - L : ℕ) : ZMod p) := by
      have : (2 : ZMod p) * (a - (((p + 1) / 2 - L : ℕ) : ZMod p)) = 0 := by
        have hnat : 2 * ((p + 1) / 2 - L) + (2 * L - 1) = p := by omega
        have hz : ((2 * ((p + 1) / 2 - L) + (2 * L - 1) : ℕ) : ZMod p) = 0 := by
          rw [hnat, ZMod.natCast_self]
        push_cast at hz
        rw [show A.card - 1 = 2 * L - 1 by omega] at h2a
        linear_combination h2a - hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
    refine ⟨L, hcard_eq, ?_⟩
    rw [hA_eq, hcard_eq, ha_val]
    apply image_congr
    intro k _
    dsimp only
    rw [Nat.cast_add]

private lemma mid_small_step {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (A : Finset (ZMod p)) (L m : ℕ) (hL_hi : L ≤ 100 * Nat.sqrt p)
    (htwice_A : ∀ y ∈ A, ∃ j : ℤ, |j| ≤ 2 * (L : ℤ) ∧ (j : ZMod p) = 2 * y)
    (xm : ℕ → ZMod p) (hxm_twice : ∀ k : ℕ, 2 * xm k = ((2 * k + 1 : ℕ) : ZMod p))
    (hm_lt : m < L - 1) (h1 : (xm m) ^ 3 ∈ A) (h2 : (xm (m + 1)) ^ 3 ∈ A) :
    6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ 16 * L ∨
      ∃ t ∈ Icc 1 240001,
        t * p ≤ 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 + 16 * L ∧
          6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ t * p + 16 * L := by
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  obtain ⟨j1, hj1, hj1eq⟩ := htwice_A ((xm m) ^ 3) h1
  obtain ⟨j2, hj2, hj2eq⟩ := htwice_A ((xm (m + 1)) ^ 3) h2
  let u : ℕ := 2 * m + 1
  have hu_le : u ≤ 2 * L := by omega
  have hmod : ((((6 * u ^ 2 + 12 * u + 8 : ℕ) : ℤ) - 4 * (j2 - j1) : ℤ) : ZMod p) = 0 := by
    have hxm1 : 2 * xm (m + 1) = ((u + 2 : ℕ) : ZMod p) := by
      rw [hxm_twice]
      exact congrArg (fun k : ℕ => (k : ZMod p)) (by omega : 2 * (m + 1) + 1 = u + 2)
    have hxm0 : 2 * xm m = (u : ZMod p) := by rw [hxm_twice]
    push_cast
    rw [hj2eq, hj1eq]
    have hc1 : (2 * xm m) ^ 3 = 8 * (xm m) ^ 3 := by ring
    have hc2 : (2 * xm (m + 1)) ^ 3 = 8 * (xm (m + 1)) ^ 3 := by ring
    rw [hxm0] at hc1
    rw [hxm1] at hc2
    push_cast at hc2
    linear_combination hc2 - hc1
  have hdvd : (p : ℤ) ∣ ((6 * u ^ 2 + 12 * u + 8 : ℕ) : ℤ) - 4 * (j2 - j1) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hz_abs : |4 * (j2 - j1)| ≤ ((16 * L : ℕ) : ℤ) := by
    have := abs_sub j2 j1
    rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num]
    push_cast; linarith
  have h16L_lt : 16 * L < p := by
    have h1 : 1600 * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hT : ((6 * u ^ 2 + 12 * u + 8 : ℕ) : ℤ) + ((16 * L : ℕ) : ℤ) <
      ((240001 : ℤ) + 1) * (p : ℤ) := by
    have hsq : (Nat.sqrt p : ℤ) ^ 2 ≤ (p : ℤ) := by
      have : (Nat.sqrt p : ℤ) * (Nat.sqrt p : ℤ) ≤ (p : ℤ) := by exact_mod_cast hsqrt_le
      linarith [sq (Nat.sqrt p : ℤ)]
    have hsg : (10 ^ 10 : ℤ) ≤ (Nat.sqrt p : ℤ) := by exact_mod_cast hsqrt_ge
    have hLu : (u : ℤ) ≤ 200 * (Nat.sqrt p : ℤ) := by exact_mod_cast (by omega : u ≤ 200 * Nat.sqrt p)
    have hLz : (L : ℤ) ≤ 100 * (Nat.sqrt p : ℤ) := by exact_mod_cast hL_hi
    have hu2 : (u : ℤ) ^ 2 ≤ 40000 * (Nat.sqrt p : ℤ) ^ 2 := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hLu 2
      linarith
    have hlin : 12 * (u : ℤ) + 8 + 16 * (L : ℤ) < (p : ℤ) := by
      have h4001 : (4001 : ℤ) ≤ (Nat.sqrt p : ℤ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h4001 (by linarith : (0 : ℤ) ≤ (Nat.sqrt p : ℤ))
      have : 4001 * (Nat.sqrt p : ℤ) ≤ (Nat.sqrt p : ℤ) ^ 2 := by linarith [sq (Nat.sqrt p : ℤ)]
      linarith
    push_cast; linarith
  exact int_dvd_bucket (6 * u ^ 2 + 12 * u + 8) (16 * L) 240001 (4 * (j2 - j1)) hdvd hz_abs h16L_lt hT

private lemma single_interval_mid_small_bound {p : ℕ} [Fact p.Prime] (hp : 10 ^ 20 ≤ p)
    (hp3 : p % 3 = 2) (L : ℕ) (hL_lo : 5 * 10 ^ 9 ≤ L) (hL_hi : L ≤ 100 * Nat.sqrt p) :
    let A := (range (2 * L)).image (fun k : ℕ => (((p + 1) / 2 - L + k : ℕ) : ZMod p))
    (A.card : ℝ) ≤ 8 * ((((A.image (· + 1)) \ A).card : ℝ) +
      (((A.image (· ^ 3)) \ A).card : ℝ)) := by
  intro A
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hsqrt_le : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hsqrt_ge : 10 ^ 10 ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by omega)
  have hsqrt_gt : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have h2L_lt : 2 * L < p := by nlinarith
  have hA_card : A.card = 2 * L := by
    have hinj : Set.InjOn (fun k : ℕ => (((p + 1) / 2 - L + k : ℕ) : ZMod p))
        (range (2 * L) : Set ℕ) := by
      intro j hj k hk hjk
      simp only [mem_coe, mem_range] at hj hk
      have := congrArg ZMod.val hjk
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      omega
    rw [card_image_of_injOn hinj, card_range]
  have htwice_A (y : ZMod p) (hy : y ∈ A) :
      ∃ j : ℤ, |j| ≤ 2 * (L : ℤ) ∧ (j : ZMod p) = 2 * y := by
    simp only [A, mem_image, mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    refine ⟨(2 * k : ℤ) + 1 - 2 * L, ?_, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · have hnat : 2 * ((p + 1) / 2 - L + k) + 2 * L = p + (2 * k + 1) := by omega
      have hz : ((2 * ((p + 1) / 2 - L + k) + 2 * L : ℕ) : ZMod p) =
          ((p + (2 * k + 1) : ℕ) : ZMod p) := congrArg Nat.cast hnat
      push_cast at hz
      rw [ZMod.natCast_self, zero_add] at hz
      push_cast; linear_combination -hz
  -- Right half of A: x(m) = (p + 1)/2 + m for m ∈ range L, so 2 * x(m) = 2 * m + 1.
  let Ecube := ((A.image (· ^ 3)) \ A).card
  let Eadd := ((A.image (· + 1)) \ A).card
  let xm (m : ℕ) : ZMod p := (((p + 1) / 2 + m : ℕ) : ZMod p)
  have hxm_mem (m : ℕ) (hm : m < L) : xm m ∈ A := by
    refine mem_image.mpr ⟨L + m, mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  have hxm_twice (m : ℕ) : 2 * xm m = ((2 * m + 1 : ℕ) : ZMod p) := by
    have hnat : 2 * ((p + 1) / 2 + m) = p + (2 * m + 1) := by omega
    have hz : ((2 * ((p + 1) / 2 + m) : ℕ) : ZMod p) = ((p + (2 * m + 1) : ℕ) : ZMod p) :=
      congrArg Nat.cast hnat
    push_cast at hz
    rw [ZMod.natCast_self, zero_add] at hz
    simp only [xm]; push_cast; exact hz
  let S2 := (range (L - 1)).filter (fun m => (xm m) ^ 3 ∈ A ∧ (xm (m + 1)) ^ 3 ∈ A)
  have hS2_lb : L - 1 ≤ S2.card + 2 * Ecube := by
    let B1 := (range (L - 1)).filter (fun m => (xm m) ^ 3 ∉ A)
    let B2 := (range (L - 1)).filter (fun m => (xm (m + 1)) ^ 3 ∉ A)
    have hsub : range (L - 1) ⊆ S2 ∪ B1 ∪ B2 := by
      intro m hm
      by_cases h1 : (xm m) ^ 3 ∈ A
      · by_cases h2 : (xm (m + 1)) ^ 3 ∈ A
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hm, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm, h1⟩))
    have hB1 : B1.card ≤ Ecube := by
      have hinj : Set.InjOn (fun m : ℕ => (xm m) ^ 3) (B1 : Set ℕ) := by
        intro a ha b hb hab
        have hba := (OMA.R_mo_168426_R1.cubePerm hp3).injective hab
        simp only [B1, mem_coe, mem_filter, mem_range] at ha hb
        have := congrArg ZMod.val hba
        simp only [xm] at this
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
        omega
      rw [← card_image_of_injOn hinj]
      refine card_le_card ?_
      intro y hy
      simp only [B1, mem_image, mem_filter, mem_range] at hy
      obtain ⟨m, ⟨hm, hnc⟩, rfl⟩ := hy
      exact mem_sdiff.mpr ⟨mem_image_of_mem (· ^ 3) (hxm_mem m (by omega)), hnc⟩
    have hB2 : B2.card ≤ Ecube := by
      have hinj : Set.InjOn (fun m : ℕ => (xm (m + 1)) ^ 3) (B2 : Set ℕ) := by
        intro a ha b hb hab
        have hba := (OMA.R_mo_168426_R1.cubePerm hp3).injective hab
        simp only [B2, mem_coe, mem_filter, mem_range] at ha hb
        have := congrArg ZMod.val hba
        simp only [xm] at this
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
        omega
      rw [← card_image_of_injOn hinj]
      refine card_le_card ?_
      intro y hy
      simp only [B2, mem_image, mem_filter, mem_range] at hy
      obtain ⟨m, ⟨hm, hnc⟩, rfl⟩ := hy
      exact mem_sdiff.mpr ⟨mem_image_of_mem (· ^ 3) (hxm_mem (m + 1) (by omega)), hnc⟩
    have hc := card_le_card hsub
    have u1 := card_union_le (S2 ∪ B1) B2
    have u2 := card_union_le S2 B1
    simp only [card_range] at hc
    omega
  -- Split S2 using u = 2*m + 1: (u + 2)^3 - u^3 = 6*u^2 + 12*u + 8 ≡ 4*(j2 - j1) (mod p)
  let S0 := S2.filter (fun m =>
    6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ 16 * L)
  let bucket (t : ℕ) := S2.filter (fun m =>
    t * p ≤ 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 + 16 * L ∧
      6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ t * p + 16 * L)
  -- t = 0: u^3 = 4 * j1 in Z, so u^3 ≤ 8 * L
  have hS0_le : 16 * S0.card ≤ L := by
    have hsub0 : S0 ⊆ range (L / 16) := by
      intro m hm
      have hmS2 := (mem_filter.mp hm).1
      have hquad := (mem_filter.mp hm).2
      have h1 := (mem_filter.mp hmS2).2.1
      obtain ⟨j1, hj1, hj1eq⟩ := htwice_A _ h1
      let u : ℕ := 2 * m + 1
      have hu_lt_p : 2 * u ^ 3 < p := by
        have hu2 : u ^ 2 ≤ 3 * L := by
          have : 6 * u ^ 2 ≤ 16 * L := by
            change 6 * (2 * m + 1) ^ 2 ≤ 16 * L
            omega
          omega
        have h1000 : 1000 * u ≤ Nat.sqrt p := by
          have : (1000 * u) ^ 2 ≤ Nat.sqrt p * Nat.sqrt p := by
            have : (1000 * u) ^ 2 = 1000000 * u ^ 2 := by ring
            nlinarith
          nlinarith
        have hu3 : 2 * u ^ 3 ≤ 600 * u * Nat.sqrt p := by
          have : u ^ 3 = u * u ^ 2 := by ring
          nlinarith
        have : 600 * u * Nat.sqrt p < Nat.sqrt p * Nat.sqrt p := by nlinarith
        omega
      have hmod1 : ((((u : ℤ) ^ 3 - 4 * j1 : ℤ) : ZMod p)) = 0 := by
        have hc : (2 * xm m) ^ 3 = 8 * (xm m) ^ 3 := by ring
        rw [hxm_twice] at hc
        push_cast
        rw [hj1eq]
        linear_combination hc
      obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod1
      have hs' : (u : ℤ) ^ 3 - 4 * j1 = s * (p : ℤ) := by linarith
      have h4j : |4 * j1| ≤ 8 * (L : ℤ) := by
        rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num]; linarith
      have hs0 : s = 0 := by
        have hlt_sp : |s * (p : ℤ)| < (p : ℤ) := by
          have habs : |(u : ℤ) ^ 3 - 4 * j1| ≤ (u : ℤ) ^ 3 + |4 * j1| := by
            have htri := abs_sub ((u : ℤ) ^ 3) (4 * j1)
            have hu3_nn : (0 : ℤ) ≤ (u : ℤ) ^ 3 := by positivity
            rwa [abs_of_nonneg hu3_nn] at htri
          rw [hs'] at habs
          have hu3_z : 2 * (u : ℤ) ^ 3 < (p : ℤ) := by exact_mod_cast hu_lt_p
          have h16L : 16 * (L : ℤ) ≤ (p : ℤ) := by
            have h1 : 1600 * Nat.sqrt p ≤ Nat.sqrt p * Nat.sqrt p :=
              Nat.mul_le_mul_right _ (by omega)
            exact_mod_cast (by omega : 16 * L ≤ p)
          linarith
        have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
        rw [abs_mul, abs_of_pos hp_pos_z] at hlt_sp
        have : |s| < 1 := by
          by_contra hge
          push Not at hge
          have := mul_le_mul_of_nonneg_right hge hp_pos_z.le
          linarith
        have := abs_lt.mp this
        omega
      rw [hs0, zero_mul] at hs'
      have hu3_le : u ^ 3 ≤ 8 * L := by
        have : (u : ℤ) ^ 3 ≤ 8 * (L : ℤ) := by
          have := (abs_le.mp h4j).2; linarith
        exact_mod_cast this
      refine mem_range.mpr ?_
      by_contra hge
      have hbig : L ≤ 16 * m + 15 := by omega
      have h16 : L ≤ 8 * u + 7 := by omega
      have hu100 : 100 ≤ u := by omega
      have h9u : L ≤ 9 * u := by omega
      have h72 : 8 * L ≤ 72 * u := by omega
      have hu2_gt : 100 ≤ u ^ 2 := by
        have := Nat.mul_le_mul hu100 hu100
        have : 10000 ≤ u ^ 2 := by simpa [pow_two] using this
        omega
      have hu3_ge : 100 * u ≤ u ^ 3 := by
        have := Nat.mul_le_mul_right u hu2_gt
        calc 100 * u ≤ u ^ 2 * u := this
          _ = u ^ 3 := by ring
      omega
    have := card_le_card hsub0
    simp only [card_range] at this
    omega
  -- t ≥ 1: each bucket has width ≤ 534 in m
  have hbucket_le (t : ℕ) (ht : t ∈ Icc 1 240001) : (bucket t).card ≤ 535 := by
    by_cases hne : (bucket t).Nonempty
    · let a := (bucket t).min' hne
      let b := (bucket t).max' hne
      have ha := mem_filter.mp (min'_mem (bucket t) hne)
      have hb := mem_filter.mp (max'_mem (bucket t) hne)
      have hab : a ≤ b := min'_le (bucket t) b (max'_mem (bucket t) hne)
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      let ua := 2 * a + 1
      let ub := 2 * b + 1
      have ha_lb : p ≤ 2 * (6 * ua ^ 2 + 12 * ua + 8) := by
        have h1p : p ≤ t * p := Nat.le_mul_of_pos_left p (by omega)
        have h32L : 32 * L ≤ p := by
          have : 3200 * Nat.sqrt p ≤ Nat.sqrt p * Nat.sqrt p :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        have h1 : t * p ≤ 6 * ua ^ 2 + 12 * ua + 8 + 16 * L := ha.2.1
        omega
      have hua_ge : Nat.sqrt p ≤ 4 * ua := by
        by_contra hlt
        have hlt1 : 4 * ua + 1 ≤ Nat.sqrt p := by omega
        have hsqa : 16 * ua ^ 2 + 8 * ua + 1 ≤ p := by
          have h1 : (4 * ua + 1) * (4 * ua + 1) ≤ Nat.sqrt p * Nat.sqrt p :=
            Nat.mul_le_mul hlt1 hlt1
          calc 16 * ua ^ 2 + 8 * ua + 1 = (4 * ua + 1) * (4 * ua + 1) := by ring
            _ ≤ Nat.sqrt p * Nat.sqrt p := h1
            _ ≤ p := hsqrt_le
        have hlt2 : 2 * (6 * ua ^ 2 + 12 * ua + 8) < p := by
          by_cases hua4 : ua ≤ 4
          · have hsq4 : ua ^ 2 ≤ 16 := Nat.pow_le_pow_left hua4 2
            omega
          · have hua5 : 5 ≤ ua := by omega
            have h5 : 5 * ua ≤ ua ^ 2 := by
              have := Nat.mul_le_mul_right ua hua5
              simpa [pow_two] using this
            omega
        omega
      have hdiff : 6 * (ub ^ 2 - ua ^ 2) + 12 * (ub - ua) ≤ 32 * L := by
        have h1 : t * p ≤ 6 * ua ^ 2 + 12 * ua + 8 + 16 * L := ha.2.1
        have h2 : 6 * ub ^ 2 + 12 * ub + 8 ≤ t * p + 16 * L := hb.2.2
        have h3 : 6 * ua ^ 2 ≤ 6 * ub ^ 2 :=
          Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega : ua ≤ ub) 2)
        omega
      have hba : b - a ≤ 534 := by
        let d := b - a
        have hb_eq : b = a + d := (Nat.add_sub_cancel' hab).symm
        have hfact : 24 * ua * d ≤ 6 * (ub ^ 2 - ua ^ 2) + 12 * (ub - ua) := by
          have hub_eq : ub = ua + 2 * d := by simp only [ua, ub, hb_eq]; ring
          have hsub_sq : ub ^ 2 - ua ^ 2 = 4 * ua * d + 4 * d ^ 2 := by
            rw [hub_eq]
            have : (ua + 2 * d) ^ 2 = ua ^ 2 + (4 * ua * d + 4 * d ^ 2) := by ring
            omega
          rw [hsub_sq]
          calc
            24 * ua * d = 6 * (4 * ua * d) := by ring
            _ ≤ 6 * (4 * ua * d + 4 * d ^ 2) + 12 * (ub - ua) := by omega
        have h6sp : 6 * Nat.sqrt p * d ≤ 3200 * Nat.sqrt p := by
          have h1 : 6 * Nat.sqrt p * d ≤ 24 * ua * d :=
            Nat.mul_le_mul_right d (by omega)
          omega
        by_contra hgt
        have h535 : 535 ≤ d := by omega
        have hbig : 6 * Nat.sqrt p * 535 ≤ 6 * Nat.sqrt p * d :=
          Nat.mul_le_mul_left (6 * Nat.sqrt p) h535
        omega
      have hsub_b : bucket t ⊆ Icc a b := fun m hm =>
        mem_Icc.mpr ⟨min'_le _ _ hm, le_max' _ _ hm⟩
      have := card_le_card hsub_b
      simp only [Nat.card_Icc] at this
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp
  have hS2_ub : S2.card ≤ S0.card + 240001 * 535 := by
    have hcov : ∀ m ∈ S2, m ∈ S0 ∨ ∃ t ∈ Icc 1 240001,
        t * p ≤ 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 + 16 * L ∧
          6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ t * p + 16 * L := by
      intro m hm
      have hm_lt : m < L - 1 := mem_range.mp (mem_filter.mp hm).1
      have hp2 := (mem_filter.mp hm).2
      exact (mid_small_step hp A L m hL_hi htwice_A xm hxm_twice hm_lt hp2.1 hp2.2).imp
        (fun h0 => mem_filter.mpr ⟨hm, h0⟩) id
    have hraw := card_le_of_prop_cover S2 S0 (Icc 1 240001)
      (fun t m => t * p ≤ 6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 + 16 * L ∧
        6 * (2 * m + 1) ^ 2 + 12 * (2 * m + 1) + 8 ≤ t * p + 16 * L) 535 hcov hbucket_le
    simpa [Nat.card_Icc] using hraw
  have hnat : A.card ≤ 8 * (Eadd + Ecube) := by omega
  exact_mod_cast hnat

end Helpers

/-! Part 6: Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_mo_168426_R1_H2_R1.H1 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩ ⟨C3, hC3, h3⟩
  let C : ℝ := max (10 ^ 20 : ℝ) (max C1 (max C2 C3))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 20) (le_max_left _ _)
  have hC1_le : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2_le : C2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3_le : C3 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h16_le : (16 : ℝ) ≤ C := (by norm_num : (16 : ℝ) ≤ 10 ^ 20).trans (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro p inst hp b hsym hvals
  let A0 : Finset (ZMod p) := univ.filter (fun x => b x = 1)
  have hb_ind (x : ZMod p) : b x = if x ∈ A0 then 1 else 0 := by
    rcases hvals x with h0 | h1v
    · simp [A0, h0]
    · simp [A0, h1v]
  have hA0_sym : ∀ x : ZMod p, -x ∈ A0 ↔ x ∈ A0 := by
    intro x; simp [A0, hsym]
  have hsum_b : (∑ x : ZMod p, b x) = (A0.card : ℝ) := by
    simp_rw [hb_ind]; simp
  have hsum_1b : (∑ x : ZMod p, (1 - b x)) = (A0ᶜ.card : ℝ) := by
    calc
      (∑ x : ZMod p, (1 - b x)) = ∑ x : ZMod p, if x ∈ A0ᶜ then (1 : ℝ) else 0 := by
          apply sum_congr rfl; intro x _
          rw [hb_ind]; by_cases hx : x ∈ A0 <;> simp [hx]
      _ = (A0ᶜ.card : ℝ) := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hE_eq : (∑ x : ZMod p, ((b (x + 1) - b x) ^ 2 + (b (x ^ 3) - b x) ^ 2)) =
      2 * ((((A0.image (· + 1)) \ A0).card : ℝ) + (((A0.image (· ^ 3)) \ A0).card : ℝ)) := by
    rw [sum_add_distrib]
    simp_rw [hb_ind]
    rw [ind_energy_eq A0 (· + 1) (Equiv.addRight (1 : ZMod p)).bijective,
      ind_energy_eq A0 (· ^ 3) (OMA.R_mo_168426_R1.cubePerm hp)]
    ring
  -- Replace A0 by its complement if A0.card > p / 2
  have hex_A : ∃ A : Finset (ZMod p), (∀ x, -x ∈ A ↔ x ∈ A) ∧ 2 * A.card ≤ p ∧
      min (∑ x : ZMod p, b x) (∑ x : ZMod p, (1 - b x)) = (A.card : ℝ) ∧
      (∑ x : ZMod p, ((b (x + 1) - b x) ^ 2 + (b (x ^ 3) - b x) ^ 2)) =
        2 * ((((A.image (· + 1)) \ A).card : ℝ) + (((A.image (· ^ 3)) \ A).card : ℝ)) := by
    have hcomp_card : A0.card + A0ᶜ.card = p := by
      rw [card_add_card_compl, ZMod.card]
    by_cases hle : A0.card ≤ A0ᶜ.card
    · refine ⟨A0, hA0_sym, by omega, ?_, hE_eq⟩
      rw [hsum_b, hsum_1b, min_eq_left (by exact_mod_cast hle)]
    · refine ⟨A0ᶜ, fun x => by simp [hA0_sym], by omega, ?_, ?_⟩
      · rw [hsum_b, hsum_1b, min_eq_right (by exact_mod_cast (by omega : A0ᶜ.card ≤ A0.card))]
      · rw [hE_eq, sdiff_image_compl_card A0 (· + 1) (Equiv.addRight (1 : ZMod p)).bijective,
          sdiff_image_compl_card A0 (· ^ 3) (OMA.R_mo_168426_R1.cubePerm hp)]
  obtain ⟨A, hAsym, hAhalf, hmin_eq, hEA_eq⟩ := hex_A
  rw [hmin_eq, hEA_eq]
  let Eadd := ((A.image (· + 1)) \ A).card
  let Ecube := ((A.image (· ^ 3)) \ A).card
  have hEadd_nn : (0 : ℝ) ≤ (Eadd : ℝ) := Nat.cast_nonneg _
  have hEcube_nn : (0 : ℝ) ≤ (Ecube : ℝ) := Nat.cast_nonneg _
  have hEnn : (0 : ℝ) ≤ (Eadd : ℝ) + (Ecube : ℝ) := add_nonneg hEadd_nn hEcube_nn
  suffices hgoal : (A.card : ℝ) ≤ C * ((Eadd : ℝ) + (Ecube : ℝ)) by
    linarith [mul_nonneg hC_pos.le hEnn]
  by_cases hAempty : A.card = 0
  · rw [hAempty, Nat.cast_zero]; exact mul_nonneg hC_pos.le hEnn
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hA_ne_univ : A ≠ univ := by
    intro hu
    rw [hu, card_univ, ZMod.card] at hAhalf
    have := (Fact.out : p.Prime).pos
    omega
  have hEadd_pos : 1 ≤ Eadd := add_edge_pos A hAne hA_ne_univ
  -- Case 1: small prime p < 10^20
  by_cases hp_big : 10 ^ 20 ≤ p
  swap
  · have hnat : A.card ≤ 10 ^ 20 * (Eadd + Ecube) := by nlinarith
    exact (show (A.card : ℝ) ≤ (10 ^ 20 : ℝ) * ((Eadd : ℝ) + (Ecube : ℝ)) by
      exact_mod_cast hnat).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hEnn)
  -- Case 2: small set A.card ≤ 10^10
  by_cases hcard_big : 10 ^ 10 < A.card
  swap
  · have hnat : A.card ≤ 10 ^ 10 * (Eadd + Ecube) := by nlinarith
    have h10 : (10 ^ 10 : ℝ) ≤ C := (by norm_num : (10 ^ 10 : ℝ) ≤ 10 ^ 20).trans (le_max_left _ _)
    exact (show (A.card : ℝ) ≤ (10 ^ 10 : ℝ) * ((Eadd : ℝ) + (Ecube : ℝ)) by
      exact_mod_cast hnat).trans (mul_le_mul_of_nonneg_right h10 hEnn)
  -- Case 3: low additive boundary (Fourier + Van der Corput)
  by_cases hhigh : (A.card : ℝ) < 64 * (Eadd : ℝ) ^ 2 * (1 + Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)
  swap
  · exact (fourier_low_boundary_bound hp_big hp A hAhalf (le_of_not_gt hhigh)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hEnn)
  -- Case 4: single symmetric interval Eadd = 1
  by_cases hE2 : 2 ≤ Eadd
  swap
  · have hE1 : Eadd = 1 := by omega
    have hp_odd : p % 2 = 1 := by
      rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    obtain ⟨a, hA_int, hcases⟩ := single_interval_decomp hp_odd A hAsym hAne hAhalf hE1
    by_cases hL100 : 100 * A.card ≤ p
    · rcases hcases with ⟨_, hwin0⟩ | ⟨_, L, hcardL, hAmid⟩
      · by_cases hKsmall : A.card / 2 ≤ 100 * Nat.sqrt p
        · exact (short_window_bound hp_big hp A hAsym hcard_big
            (fun x hx => (hwin0 x hx).trans hKsmall)).trans
            (mul_le_mul_of_nonneg_right h16_le hEnn)
        · have hL_lo : 200 * Nat.sqrt p ≤ A.card := by omega
          have hlg := single_interval_large_bound hp_big hp a A.card hL_lo hL100
          rw [← hA_int] at hlg
          have : (A.card : ℝ) ≤ 2 * ((Eadd : ℝ) + (Ecube : ℝ)) := by linarith
          exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hEnn)
      · by_cases hLsmall : L ≤ 100 * Nat.sqrt p
        · have hmid := single_interval_mid_small_bound hp_big hp L (by omega) hLsmall
          rw [← hAmid] at hmid
          exact hmid.trans (mul_le_mul_of_nonneg_right (by linarith) hEnn)
        · have hL_lo : 200 * Nat.sqrt p ≤ A.card := by omega
          have hlg := single_interval_large_bound hp_big hp a A.card hL_lo hL100
          rw [← hA_int] at hlg
          have : (A.card : ℝ) ≤ 2 * ((Eadd : ℝ) + (Ecube : ℝ)) := by linarith
          exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hEnn)
    · -- A.card > p / 100 with Eadd = 1 is killed by Fourier low-boundary bound
      have hlog_le : 1 + Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) / 80 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        let q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 20)
        have hq_pos : 0 < q := Real.rpow_pos_of_pos hp_pos _
        have h20 : (10 : ℝ) ≤ q := by
          have : ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by exact_mod_cast hp_big
          have hpow := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 20)
          have hcancel : ((10 : ℝ) ^ 20) ^ ((1 : ℝ) / 20) = 10 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          linarith
        have hlog20 : Real.log (p : ℝ) = 20 * Real.log q := by
          simp only [q]; rw [Real.log_rpow hp_pos]; ring
        have hlb20 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
        have hq5 : q ^ 5 = (p : ℝ) ^ ((1 : ℝ) / 4) := by
          simp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
        have hq4 : (1600 : ℝ) ≤ q ^ 4 := by
          have : (10 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) h20 4
          linarith
        nlinarith
      have hsq : 64 * (1 : ℝ) ^ 2 * (1 + Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) ≤
          (p : ℝ) / 100 := by
        have hlog_nn : 0 ≤ 1 + Real.log (p : ℝ) := by
          have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          linarith
        have hpow_sq : ((p : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (p : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
        have hlog_sq : (1 + Real.log (p : ℝ)) ^ 2 ≤ ((p : ℝ) ^ ((1 : ℝ) / 4) / 80) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        have hsp_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
        have hsp_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        nlinarith
      rw [hE1] at hhigh; push_cast at hhigh
      have : (p : ℝ) / 100 ≤ (A.card : ℝ) := by
        have : (p : ℝ) ≤ 100 * (A.card : ℝ) := by exact_mod_cast (by omega : p ≤ 100 * A.card)
        linarith
      linarith
  -- Case 5: short symmetric window A ⊆ [-100 √p, 100 √p]
  by_cases hnotwin : ∃ x ∈ A, 100 * Nat.sqrt p < min x.val (-x).val
  swap
  · push Not at hnotwin
    exact (short_window_bound hp_big hp A hAsym hcard_big hnotwin).trans
      (mul_le_mul_of_nonneg_right h16_le hEnn)
  -- Split remaining cuts into H1 (sparse), H2 (intermediate), and H3 (dense)
  by_cases hsparse : A.card ^ 2 ≤ p
  · exact (h1 p hp hp_big A hAsym hcard_big hsparse hE2 hnotwin).trans
      (mul_le_mul_of_nonneg_right hC1_le hEnn)
  · by_cases hinter : 16 * A.card < p
    · exact (h2 p hp hp_big A hAsym (by omega) hinter hE2 hhigh).trans
        (mul_le_mul_of_nonneg_right hC2_le hEnn)
    · exact (h3 p hp hp_big A hAsym (by omega) hAhalf hE2 hhigh).trans
        (mul_le_mul_of_nonneg_right hC3_le hEnn)

end OMA.R_mo_168426_R1_H2_R1_H1_R1
