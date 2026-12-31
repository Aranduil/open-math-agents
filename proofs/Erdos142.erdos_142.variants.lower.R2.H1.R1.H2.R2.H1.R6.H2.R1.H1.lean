import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1

open Finset

private lemma no_pos_ap_of_isAPOfLengthFree {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1.H1 := by
  classical
  intro k N hk hN S hS hfree_set
  have hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S :=
    no_pos_ap_of_isAPOfLengthFree (by omega) hfree_set
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k * N) (by positivity)
  refine ⟨p, hp, hlt, by rw [show 2 * (2 * k * N) = 4 * k * N by ring] at hle; exact hle,
    S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
    have hyN : y ≤ N := (Finset.mem_Icc.mp (hS hy)).2
    have hNp : 2 * N < p := by
      have : 2 * N ≤ 2 * k * N := by
        calc 2 * N = 2 * 1 * N := by ring
          _ ≤ 2 * k * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (by omega))
      omega
    have hxv : (x : ZMod p).val = (y : ZMod p).val := congrArg ZMod.val hxy
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hxv
    exact hxv
  · intro a d hd
    by_contra! hall
    have hex : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i hi
      obtain ⟨x, hxS, hxe⟩ := Finset.mem_image.mp (hall ⟨i, hi⟩)
      exact ⟨x, hxS, hxe⟩
    choose x hxS hxe using hex
    let y : ℕ → ℕ := fun i => if hi : i < k then x i hi else 0
    have hyS : ∀ i < k, y i ∈ S := fun i hi => by simp only [y, dif_pos hi]; exact hxS i hi
    have hye : ∀ i < k, (y i : ZMod p) = a + (i : ZMod p) * d := fun i hi => by
      simp only [y, dif_pos hi]; exact hxe i hi
    have hy_le : ∀ i < k, y i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hyS i hi))).2
    have hNp : 2 * N < p := by
      have : 2 * N ≤ 2 * k * N := by
        calc 2 * N = 2 * 1 * N := by ring
          _ ≤ 2 * k * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (by omega))
      omega
    have hne01 : y 0 ≠ y 1 := by
      intro heq
      have h0 := hye 0 (by omega)
      have h1 := hye 1 (by omega)
      rw [heq] at h0
      have hdiff : d = 0 := by
        have h0' : a + (0 : ℕ) * d = (y 1 : ZMod p) := h0.symm
        have h1' : a + (1 : ℕ) * d = (y 1 : ZMod p) := h1.symm
        have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0'.trans h1'.symm
        simpa using this
      exact hd hdiff
    have hmid : ∀ i : ℕ, i + 2 < k → y i + y (i + 2) = 2 * y (i + 1) := by
      intro i hi
      have h0 := hye i (by omega)
      have h1 := hye (i + 1) (by omega)
      have h2 := hye (i + 2) (by omega)
      have hz : ((y i + y (i + 2) : ℕ) : ZMod p) = ((2 * y (i + 1) : ℕ) : ZMod p) := by
        push_cast
        rw [h0, h1, h2]
        push_cast
        ring
      have hval := congrArg ZMod.val hz
      have hl_lt : y i + y (i + 2) < p := by
        have := hy_le i (by omega)
        have := hy_le (i + 2) (by omega)
        omega
      have hr_lt : 2 * y (i + 1) < p := by
        have := hy_le (i + 1) (by omega)
        omega
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl_lt,
        Nat.mod_eq_of_lt hr_lt] at hval
      exact hval
    rcases lt_or_gt_of_ne hne01 with hinc | hdec
    · let t := y 1 - y 0
      have ht : 0 < t := by omega
      have hlin : ∀ i < k, y i = y 0 + i * t := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          rcases i with _ | _ | i
          · simp
          · simp [t]; omega
          · have h1 := ih i (by omega) (by omega)
            have h2 := ih (i + 1) (by omega) (by omega)
            have hm := hmid i hi
            have hmul : (i + 1 + 1) * t = (i + 1) * t + t := by ring
            have hmul1 : (i + 1) * t = i * t + t := by ring
            have h_rhs : y (i + 1 + 1) = y (i + 2) := rfl
            omega
      exact hfree ⟨y 0, t, ht, fun i hi => (hlin i hi) ▸ hyS i hi⟩
    · let t := y 0 - y 1
      have ht : 0 < t := by omega
      have hlin : ∀ i < k, y i + i * t = y 0 := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          rcases i with _ | _ | i
          · simp
          · simp [t]; omega
          · have h1 := ih i (by omega) (by omega)
            have h2 := ih (i + 1) (by omega) (by omega)
            have hm := hmid i hi
            have hmul : (i + 1 + 1) * t = (i + 1) * t + t := by ring
            have hmul1 : (i + 1) * t = i * t + t := by ring
            have h_rhs : y (i + 1 + 1) = y (i + 2) := rfl
            omega
      apply hfree
      refine ⟨y (k - 1), t, ht, fun j hj => ?_⟩
      have hA := hlin (k - 1) (by omega)
      have hB' := hlin (k - 1 - j) (by omega)
      have hmul : (k - 1 - j) * t + j * t = (k - 1) * t := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have heq : y (k - 1) + j * t = y (k - 1 - j) := by omega
      rw [heq]
      exact hyS (k - 1 - j) (by omega)
