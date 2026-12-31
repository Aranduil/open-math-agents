import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2
open ZMod (val_natCast_of_lt)


namespace CyclicEmbed

open Finset

lemma wraparound_free_embed {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have := hS x hx
    have := hS y hy
    have hval := congrArg ZMod.val hxy
    rwa [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hval
  refine ⟨card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  choose xs hxsS hxseq using fun i (hi : i < k) => mem_image.1 (hmem i hi)
  have hxs_le : ∀ i (hi : i < k), xs i hi ≤ N := fun i hi => hS _ (hxsS i hi)
  have hstep : ∀ i (hi : i + 1 < k),
      xs (i + 1) hi + xs 0 (by omega) = xs i (by omega) + xs 1 (by omega) := by
    intro i hi
    have hEqZ : ((xs (i + 1) hi + xs 0 (by omega) : ℕ) : ZMod p) =
        ((xs i (by omega) + xs 1 (by omega) : ℕ) : ZMod p) := by
      push_cast
      rw [hxseq (i + 1) hi, hxseq 0 (by omega), hxseq i (by omega), hxseq 1 (by omega)]
      push_cast; ring
    have hval := congrArg ZMod.val hEqZ
    rwa [val_natCast_of_lt (by have := hxs_le (i + 1) hi; have := hxs_le 0 (by omega); omega),
      val_natCast_of_lt (by have := hxs_le i (by omega); have := hxs_le 1 (by omega); omega)]
      at hval
  have hne01 : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro heq
    have h0 := hxseq 0 (by omega)
    rw [heq] at h0
    exact hd (by simpa using h0.symm.trans (hxseq 1 (by omega)))
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · let δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ : 0 < δ := by omega
    have hind : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hs := hstep i hi
        have h1 : xs (i + 1) hi = xs i (by omega) + δ := by omega
        rw [h1, ih (by omega)]; ring
    exact hfree ⟨xs 0 (by omega), δ, hδ, fun i hi => hind i hi ▸ hxsS i hi⟩
  · let δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ : 0 < δ := by omega
    have hstep_dec : ∀ i (hi : i + 1 < k), xs i (by omega) = xs (i + 1) hi + δ := fun i hi => by
      have := hstep i hi
      omega
    have hrev : ∀ j (hj : j < k), xs (k - 1 - j) (by omega) = xs (k - 1) (by omega) + j * δ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hs := hstep_dec (k - 1 - (j + 1)) (by omega)
        have hcongr : xs (k - 1 - (j + 1) + 1) (by omega) = xs (k - 1 - j) (by omega) := by
          congr 1; omega
        rw [hcongr] at hs
        rw [hs, ih (by omega)]; ring
    exact hfree ⟨xs (k - 1) (by omega), δ, hδ, fun j hj => hrev j hj ▸ hxsS (k - 1 - j) (by omega)⟩

lemma bertrand_embed {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ (p : ℕ), p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  exact ⟨p, hp, hgt, by omega, wraparound_free_embed hk hp hgt hS hfree⟩

lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hterms i (mem_range.1 hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · rintro hno T hsub ⟨a, d, hcard, hterms⟩
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      obtain rfl : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer_r {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) ∧
      Erdos142.r k N = S.card := by
  have hk1 : 1 < k := by omega
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (apFree_iff_nat hk1).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩; simpa using h 0 (by omega)
  have hb : BddAbove C := ⟨N, by rintro _ ⟨S, hS, -, rfl⟩; simpa using Finset.card_le_card hS⟩
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, (apFree_iff_nat hk1).1 hf, he.symm⟩

end CyclicEmbed

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2.H1 := by
  intro N hN
  obtain ⟨S, hSsub, hSfree, hScard⟩ := CyclicEmbed.exists_maximizer_r (k := 4) (by decide) N
  obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := CyclicEmbed.bertrand_embed (k := 4) (by decide) (by omega)
    (fun x hx => (Finset.mem_Icc.1 (hSsub hx)).2) hSfree
  exact ⟨p, hp, hp2N, hp4N, S.image (fun x : ℕ => (x : ZMod p)), hEcard.trans hScard.symm, hEfree⟩
