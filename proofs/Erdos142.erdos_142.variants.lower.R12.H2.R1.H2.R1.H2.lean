import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R1
import Mathlib

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos142.erdos_142.variants.lower.R12.H2.R1.H2.R2.H2.
open Finset

namespace Go2

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (by simpa using hij)
    have : (k : ℕ∞) ≤ 1 := h (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact hall i (mem_range.1 hi))
      ⟨a, d, by
        show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range],
        by ext; simp [smul_eq_mul]⟩
    have : k ≤ 1 := mod_cast this
    omega
  · rintro h t ht ⟨a, d, hcard, heq⟩
    exfalso
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : t = {a} := by
        rw [heq]
        ext x
        exact ⟨by rintro ⟨n, -, rfl⟩; simp,
          fun hx => ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [Set.mem_singleton_iff.1 hx]⟩⟩
      rw [this] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · exact h a d hd fun i hi => ht (by rw [heq]; exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩)

lemma key (k N q : ℕ) (hk : 3 ≤ k) (hq : 2 * N < q + 1) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (Nat.cast : ℕ → ZMod (q + 1)) : Finset (ZMod (q + 1))) :
      Set (ZMod (q + 1))).IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff (by omega)] at hfree
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hcard, heq⟩ := hAP
  have hmem : ∀ n : ℕ, n < k → ∃ s : ℕ, s ∈ S ∧ ((s : ℕ) : ZMod (q + 1)) = a + n • d := by
    intro n hn
    have h1 : a + n • d ∈ t := by
      rw [heq]
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    have h2 := ht h1
    simp only [coe_image, Set.mem_image, mem_coe] at h2
    exact h2
  choose! f hfS hfeq using hmem
  have hbd : ∀ n, n < k → 1 ≤ f n ∧ f n ≤ N :=
    fun n hn => mem_Icc.1 (hS (hfS n hn))
  have hstep : ∀ n, n + 1 < k → (f (n + 1) : ℤ) - f n = (f 1 : ℤ) - f 0 := by
    intro n hn
    have e1 : (((f (n + 1) : ℤ) - f n - ((f 1 : ℤ) - f 0) : ℤ) : ZMod (q + 1)) = 0 := by
      push_cast
      rw [hfeq (n + 1) hn, hfeq n (by omega), hfeq 1 (by omega), hfeq 0 (by omega)]
      simp only [add_smul, one_smul, zero_smul]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e1
    have b1 := hbd (n + 1) hn
    have b2 := hbd n (by omega)
    have b3 := hbd 1 (by omega)
    have b4 := hbd 0 (by omega)
    have h0 : (f (n + 1) : ℤ) - f n - ((f 1 : ℤ) - f 0) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd e1
      rw [abs_lt]
      constructor <;> push_cast <;> omega
    omega
  have hlin : ∀ n, n < k → (f n : ℤ) = f 0 + n * ((f 1 : ℤ) - f 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep n hn
      push_cast
      linarith
  rcases lt_trichotomy ((f 1 : ℤ) - f 0) 0 with hneg | hzero | hpos
  · apply hfree (f (k - 1)) (-((f 1 : ℤ) - f 0)).toNat (by omega)
    intro i hi
    have h1 := hlin (k - 1) (by omega)
    have h2 := hlin (k - 1 - i) (by omega)
    have h3 : ((-((f 1 : ℤ) - f 0)).toNat : ℤ) = -((f 1 : ℤ) - f 0) :=
      Int.toNat_of_nonneg (by omega)
    have h4 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
    have h5 : f (k - 1) + i * (-((f 1 : ℤ) - f 0)).toNat = f (k - 1 - i) := by
      zify
      rw [h3, h1, h2, h4]
      ring
    rw [h5]
    exact mem_coe.2 (hfS _ (by omega))
  · have hd : d = 0 := by
      have h0 := hfeq 0 (by omega)
      have h1 := hfeq 1 (by omega)
      have h2 : f 1 = f 0 := by omega
      rw [h2, h0] at h1
      simpa using h1.symm
    have ht1 : t = {a} := by
      rw [heq, hd]
      ext x
      constructor
      · rintro ⟨n, -, rfl⟩
        simp
      · intro hx
        have hx' : x = a := hx
        exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
    rw [ht1] at hcard
    simp at hcard
    have : k = 1 := by exact_mod_cast hcard.symm
    omega
  · apply hfree (f 0) ((f 1 : ℤ) - f 0).toNat (by omega)
    intro i hi
    have h2 := hlin i hi
    have h3 : ((((f 1 : ℤ) - f 0).toNat : ℕ) : ℤ) = (f 1 : ℤ) - f 0 :=
      Int.toNat_of_nonneg (by omega)
    have h5 : f 0 + i * ((f 1 : ℤ) - f 0).toNat = f i := by
      zify
      rw [h3, h2]
    rw [h5]
    exact mem_coe.2 (hfS _ hi)

theorem main : ∀ k N q : ℕ, 3 ≤ k → 2 * N < q + 1 →
    (Finset.Icc 1 N).maxAPFreeCard k ≤
      (univ : Finset (ZMod (q + 1))).maxAPFreeCard k := by
  intro k N q hk hq
  classical
  unfold maxAPFreeCard
  apply Finset.sup_le
  intro S hSmem
  obtain ⟨hSsub, hSfree⟩ := mem_filter.1 hSmem
  rw [mem_powerset] at hSsub
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (q + 1)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := mem_Icc.1 (hSsub hx)
    have hy' := mem_Icc.1 (hSsub hy)
    have h1 : x % (q + 1) = y % (q + 1) := (ZMod.natCast_eq_natCast_iff' x y (q + 1)).1 hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  calc S.card = (S.image (Nat.cast : ℕ → ZMod (q + 1))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ _ := le_sup (f := card) (mem_filter.2
        ⟨mem_powerset.2 (subset_univ _), key k N q hk hq S hSsub hSfree⟩)

end Go2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R1.H2 := by
  exact Go2.main
