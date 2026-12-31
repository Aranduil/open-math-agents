import OMAReductions.R_arxiv_1908_04125_R2_H2_R1

/-!
# H1: every finite non-solvable group of order at most 100 has a minimal logarithmic signature

Credit: @chelindos-eng (proof of this step), @bigdegenenergy (reductions), @faddat (statement).

We prove that every finite non-abelian simple group `S` with `Nat.card S ≤ 100` has order `60`
and is isomorphic to `alternatingGroup (Fin 5)`:
1. Sylow's theorems, faithful coset actions (`|S| ∣ (n_p)!`), and the left-multiplication sign
   homomorphism (ruling out `|S| ≡ 2 [MOD 4]`) leave only `|S| ∈ {56, 60}` below `100`.
2. Order `56` is excluded by counting the `8 · 6 = 48` elements of order `7`.
3. For a simple group of order `60`, we construct a subgroup of index `5` (either a Sylow
   `2`-normalizer if `n_2 = 5`, or the centralizer of a nontrivial element shared by two distinct
   Sylow `2`-subgroups if `n_2 = 15`), yielding an embedding into `alternatingGroup (Fin 5)` that
   is an isomorphism by cardinality.
By strong induction on `Nat.card G`, every finite non-solvable group with `Nat.card G ≤ 100` is
simple, hence isomorphic to `alternatingGroup (Fin 5)`. Finally, we transport the explicit minimal
logarithmic signature
`[⟨(0 1 2 3 4)⟩, {1, (0 1)(2 3)}, {1, (0 2)(1 3)}, {1, (0 1 2), (0 2 1)}]`
of length `5 + 2 + 2 + 3 = 12 = 2 * 2 + 1 * 3 + 1 * 5`.
-/

namespace MLSAuxSmall

open scoped Pointwise
open Equiv

/-! ### Part 1: Explicit MLS for `alternatingGroup (Fin 5)` and transport -/

private def c5p : Perm (Fin 5) :=
  swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

private def v1p : Perm (Fin 5) :=
  swap 0 1 * swap 2 3

private def v2p : Perm (Fin 5) :=
  swap 0 2 * swap 1 3

private def c3p : Perm (Fin 5) :=
  swap 0 1 * swap 1 2

private lemma c5p_mem : c5p ∈ alternatingGroup (Fin 5) := by
  simp [c5p, Perm.mem_alternatingGroup, Perm.sign_mul]

private lemma v1p_mem : v1p ∈ alternatingGroup (Fin 5) := by
  simp [v1p, Perm.mem_alternatingGroup, Perm.sign_mul]

private lemma v2p_mem : v2p ∈ alternatingGroup (Fin 5) := by
  simp [v2p, Perm.mem_alternatingGroup, Perm.sign_mul]

private lemma c3p_mem : c3p ∈ alternatingGroup (Fin 5) := by
  simp [c3p, Perm.mem_alternatingGroup, Perm.sign_mul]

private def c5 : alternatingGroup (Fin 5) := ⟨c5p, c5p_mem⟩
private def v1 : alternatingGroup (Fin 5) := ⟨v1p, v1p_mem⟩
private def v2 : alternatingGroup (Fin 5) := ⟨v2p, v2p_mem⟩
private def c3 : alternatingGroup (Fin 5) := ⟨c3p, c3p_mem⟩

private lemma eval_c5p : c5p 0 = 1 ∧ c5p 1 = 2 ∧ c5p 2 = 3 ∧ c5p 3 = 4 ∧ c5p 4 = 0 := by
  decide

private lemma eval_v1p : v1p 0 = 1 ∧ v1p 1 = 0 ∧ v1p 2 = 3 ∧ v1p 3 = 2 ∧ v1p 4 = 4 := by
  decide

private lemma eval_v2p : v2p 0 = 2 ∧ v2p 1 = 3 ∧ v2p 2 = 0 ∧ v2p 3 = 1 ∧ v2p 4 = 4 := by
  decide

private lemma eval_c3p : c3p 0 = 1 ∧ c3p 1 = 2 ∧ c3p 2 = 0 ∧ c3p 3 = 3 ∧ c3p 4 = 4 := by
  decide

private lemma c5_pow0_4 : (1 : alternatingGroup (Fin 5)).val 4 = 4 := rfl
private lemma c5_pow1_4 : c5.val 4 = 0 := eval_c5p.2.2.2.2
private lemma c5_pow2_4 : (c5 ^ 2).val 4 = 1 := by
  change (c5p * c5p) 4 = 1; simp [Perm.mul_apply, eval_c5p]
private lemma c5_pow3_4 : (c5 ^ 3).val 4 = 2 := by
  change (c5p * (c5p * c5p)) 4 = 2; simp [Perm.mul_apply, eval_c5p]
private lemma c5_pow4_4 : (c5 ^ 4).val 4 = 3 := by
  change (c5p * (c5p * (c5p * c5p))) 4 = 3; simp [Perm.mul_apply, eval_c5p]

private lemma c3_pow0_0 : (1 : alternatingGroup (Fin 5)).val 0 = 0 := rfl
private lemma c3_pow1_0 : c3.val 0 = 1 := eval_c3p.1
private lemma c3_pow2_0 : (c3 ^ 2).val 0 = 2 := by
  change (c3p * c3p) 0 = 2; simp [Perm.mul_apply, eval_c3p]

private lemma c3_pow2_1 : (c3 ^ 2).val 1 = 0 := by
  change (c3p * c3p) 1 = 0; simp [Perm.mul_apply, eval_c3p]
private lemma c3_pow2_2 : (c3 ^ 2).val 2 = 1 := by
  change (c3p * c3p) 2 = 1; simp [Perm.mul_apply, eval_c3p]
private lemma c3_pow2_3 : (c3 ^ 2).val 3 = 3 := by
  change (c3p * c3p) 3 = 3; simp [Perm.mul_apply, eval_c3p]
private lemma c3_pow2_4 : (c3 ^ 2).val 4 = 4 := by
  change (c3p * c3p) 4 = 4; simp [Perm.mul_apply, eval_c3p]

private def A5_s4 : Finset (alternatingGroup (Fin 5)) := {1, c5, c5 ^ 2, c5 ^ 3, c5 ^ 4}
private def A5_s3 : Finset (alternatingGroup (Fin 5)) := {1, v1}
private def A5_s2 : Finset (alternatingGroup (Fin 5)) := {1, v2}
private def A5_s1 : Finset (alternatingGroup (Fin 5)) := {1, c3, c3 ^ 2}

private lemma fix4_of_mem_s3 {a : alternatingGroup (Fin 5)} (ha : a ∈ A5_s3) : a.val 4 = 4 := by
  simp only [A5_s3, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rfl
  · exact eval_v1p.2.2.2.2

private lemma fix4_of_mem_s2 {a : alternatingGroup (Fin 5)} (ha : a ∈ A5_s2) : a.val 4 = 4 := by
  simp only [A5_s2, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · rfl
  · exact eval_v2p.2.2.2.2

private lemma fix3_of_mem_s1 {a : alternatingGroup (Fin 5)} (ha : a ∈ A5_s1) : a.val 3 = 3 := by
  simp only [A5_s1, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · exact eval_c3p.2.2.2.1
  · exact c3_pow2_3

private lemma fix4_of_mem_s1 {a : alternatingGroup (Fin 5)} (ha : a ∈ A5_s1) : a.val 4 = 4 := by
  simp only [A5_s1, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · exact eval_c3p.2.2.2.2
  · exact c3_pow2_4

private def s4Elem : Fin 5 → alternatingGroup (Fin 5)
  | 0 => c5
  | 1 => c5 ^ 2
  | 2 => c5 ^ 3
  | 3 => c5 ^ 4
  | 4 => 1

private lemma s4_eval4_inj {a b : alternatingGroup (Fin 5)} (ha : a ∈ A5_s4) (hb : b ∈ A5_s4)
    (h : a.val 4 = b.val 4) : a = b := by
  have to_idx : ∀ x ∈ A5_s4, ∃ i : Fin 5, x.val 4 = i ∧ x = s4Elem i := by
    intro x hx
    simp only [A5_s4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, c5_pow0_4, rfl⟩
    · exact ⟨0, c5_pow1_4, rfl⟩
    · exact ⟨1, c5_pow2_4, rfl⟩
    · exact ⟨2, c5_pow3_4, rfl⟩
    · exact ⟨3, c5_pow4_4, rfl⟩
  obtain ⟨ia, hia, ha_eq⟩ := to_idx a ha
  obtain ⟨ib, hib, hb_eq⟩ := to_idx b hb
  have hi : ia = ib := hia.symm.trans (h.trans hib)
  rw [ha_eq, hb_eq, hi]

private lemma s4_eval4_surj (y : Fin 5) : ∃ a ∈ A5_s4, a.val 4 = y := by
  fin_cases y
  · exact ⟨c5, by simp [A5_s4], c5_pow1_4⟩
  · exact ⟨c5 ^ 2, by simp [A5_s4], c5_pow2_4⟩
  · exact ⟨c5 ^ 3, by simp [A5_s4], c5_pow3_4⟩
  · exact ⟨c5 ^ 4, by simp [A5_s4], c5_pow4_4⟩
  · exact ⟨1, by simp [A5_s4], c5_pow0_4⟩

private lemma s32_eval3_inj {a3 b3 a2 b2 : alternatingGroup (Fin 5)}
    (ha3 : a3 ∈ A5_s3) (hb3 : b3 ∈ A5_s3) (ha2 : a2 ∈ A5_s2) (hb2 : b2 ∈ A5_s2)
    (h : (a3 * a2).val 3 = (b3 * b2).val 3) : a3 = b3 ∧ a2 = b2 := by
  simp only [A5_s3, A5_s2, Finset.mem_insert, Finset.mem_singleton] at ha3 hb3 ha2 hb2
  have h1 : (1 * 1 : alternatingGroup (Fin 5)).val 3 = 3 := rfl
  have h2 : (1 * v2).val 3 = 1 := by simp [v2, eval_v2p]
  have h3 : (v1 * 1).val 3 = 2 := by simp [v1, eval_v1p]
  have h4 : (v1 * v2).val 3 = 0 := by
    change v1p (v2p 3) = 0; simp [eval_v1p, eval_v2p]
  rcases ha3 with rfl | rfl <;> rcases ha2 with rfl | rfl <;>
  rcases hb3 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
  first | exact ⟨rfl, rfl⟩ | (simp only [h1, h2, h3, h4] at h; exact absurd h (by decide))

private lemma s32_eval3_surj (y : Fin 5) (hy : y ≠ 4) :
    ∃ a3 ∈ A5_s3, ∃ a2 ∈ A5_s2, (a3 * a2).val 3 = y := by
  fin_cases y
  · exact ⟨v1, by simp [A5_s3], v2, by simp [A5_s2], by
      change v1p (v2p 3) = 0; simp [eval_v1p, eval_v2p]⟩
  · exact ⟨1, by simp [A5_s3], v2, by simp [A5_s2], by simp [v2, eval_v2p]⟩
  · exact ⟨v1, by simp [A5_s3], 1, by simp [A5_s2], by simp [v1, eval_v1p]⟩
  · exact ⟨1, by simp [A5_s3], 1, by simp [A5_s2], rfl⟩
  · exact absurd rfl hy

private lemma s1_eval0_inj {a b : alternatingGroup (Fin 5)} (ha : a ∈ A5_s1) (hb : b ∈ A5_s1)
    (h : a.val 0 = b.val 0) : a = b := by
  simp only [A5_s1, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
  first | rfl | (simp only [c3_pow0_0, c3_pow1_0, c3_pow2_0] at h; exact absurd h (by decide))

private lemma perm_eq_of_fin5 {p q : Perm (Fin 5)}
    (e0 : p 0 = q 0) (e1 : p 1 = q 1) (e2 : p 2 = q 2)
    (e3 : p 3 = q 3) (e4 : p 4 = q 4) : p = q := by
  apply Equiv.ext
  intro x
  fin_cases x
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

private lemma perm_eq_mem_s1 (k : alternatingGroup (Fin 5))
    (hk3 : k.val 3 = 3) (hk4 : k.val 4 = 4) : k ∈ A5_s1 := by
  have hk_lt : ∀ i : Fin 5, i ≠ 3 → i ≠ 4 → k.val i ≠ 3 ∧ k.val i ≠ 4 := by
    intro i hi3 hi4
    exact ⟨fun h => hi3 (k.val.injective (h.trans hk3.symm)),
           fun h => hi4 (k.val.injective (h.trans hk4.symm))⟩
  have h0 := hk_lt 0 (by decide) (by decide)
  have h1 := hk_lt 1 (by decide) (by decide)
  have h2 := hk_lt 2 (by decide) (by decide)
  have h01 : k.val 0 ≠ k.val 1 := fun h => absurd (k.val.injective h) (by decide)
  have h02 : k.val 0 ≠ k.val 2 := fun h => absurd (k.val.injective h) (by decide)
  have h12 : k.val 1 ≠ k.val 2 := fun h => absurd (k.val.injective h) (by decide)
  have hsign : Perm.sign k.val = 1 := Perm.mem_alternatingGroup.mp k.prop
  have not_odd_swap : ∀ (a b : Fin 5), a ≠ b →
      k.val 0 = swap a b 0 → k.val 1 = swap a b 1 → k.val 2 = swap a b 2 →
      swap a b 3 = 3 → swap a b 4 = 4 → False := by
    intro a b hab e0 e1 e2 e3 e4
    have heq : k.val = swap a b :=
      perm_eq_of_fin5 e0 e1 e2 (hk3.trans e3.symm) (hk4.trans e4.symm)
    rw [heq, Perm.sign_swap hab] at hsign
    exact absurd hsign (by decide)
  generalize hk0 : k.val 0 = x0 at h0 h01 h02
  generalize hk1 : k.val 1 = x1 at h1 h01 h12
  generalize hk2 : k.val 2 = x2 at h2 h02 h12
  have hlt0 : x0.val < 3 := by
    have := h0.1; have := h0.2; omega
  have hlt1 : x1.val < 3 := by
    have := h1.1; have := h1.2; omega
  have hlt2 : x2.val < 3 := by
    have := h2.1; have := h2.2; omega
  simp only [A5_s1, Finset.mem_insert, Finset.mem_singleton]
  have hcases : (x0 = 0 ∧ x1 = 1 ∧ x2 = 2) ∨ (x0 = 0 ∧ x1 = 2 ∧ x2 = 1) ∨
      (x0 = 1 ∧ x1 = 0 ∧ x2 = 2) ∨ (x0 = 1 ∧ x1 = 2 ∧ x2 = 0) ∨
      (x0 = 2 ∧ x1 = 0 ∧ x2 = 1) ∨ (x0 = 2 ∧ x1 = 1 ∧ x2 = 0) := by
    have : x0.val ≠ x1.val := fun h => h01 (Fin.ext h)
    have : x0.val ≠ x2.val := fun h => h02 (Fin.ext h)
    have : x1.val ≠ x2.val := fun h => h12 (Fin.ext h)
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
                     ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · subst e0 e1 e2
    left; exact Subtype.ext (perm_eq_of_fin5 hk0 hk1 hk2 hk3 hk4)
  · subst e0 e1 e2
    exfalso; exact not_odd_swap 1 2 (by decide) hk0 hk1 hk2 (by decide) (by decide)
  · subst e0 e1 e2
    exfalso; exact not_odd_swap 0 1 (by decide) hk0 hk1 hk2 (by decide) (by decide)
  · subst e0 e1 e2
    right; left; exact Subtype.ext (perm_eq_of_fin5
      (hk0.trans eval_c3p.1.symm) (hk1.trans eval_c3p.2.1.symm)
      (hk2.trans eval_c3p.2.2.1.symm) (hk3.trans eval_c3p.2.2.2.1.symm)
      (hk4.trans eval_c3p.2.2.2.2.symm))
  · subst e0 e1 e2
    right; right; exact Subtype.ext (perm_eq_of_fin5
      (hk0.trans c3_pow2_0.symm) (hk1.trans c3_pow2_1.symm)
      (hk2.trans c3_pow2_2.symm) (hk3.trans c3_pow2_3.symm)
      (hk4.trans c3_pow2_4.symm))
  · subst e0 e1 e2
    exfalso; exact not_odd_swap 0 2 (by decide) hk0 hk1 hk2 (by decide) (by decide)

private lemma a5_card_s4 : A5_s4.card = 5 := by
  have ne_of_val4 : ∀ {x y : alternatingGroup (Fin 5)}, x.val 4 ≠ y.val 4 → x ≠ y :=
    fun h heq => h (congrArg (fun g : alternatingGroup (Fin 5) => g.val 4) heq)
  simp only [A5_s4]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact ne_of_val4 (by rw [c5_pow3_4, c5_pow4_4]; decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_val4 (by rw [c5_pow2_4, c5_pow3_4]; decide),
           ne_of_val4 (by rw [c5_pow2_4, c5_pow4_4]; decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_val4 (by rw [c5_pow1_4, c5_pow2_4]; decide),
           ne_of_val4 (by rw [c5_pow1_4, c5_pow3_4]; decide),
           ne_of_val4 (by rw [c5_pow1_4, c5_pow4_4]; decide)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_val4 (by rw [c5_pow0_4, c5_pow1_4]; decide),
           ne_of_val4 (by rw [c5_pow0_4, c5_pow2_4]; decide),
           ne_of_val4 (by rw [c5_pow0_4, c5_pow3_4]; decide),
           ne_of_val4 (by rw [c5_pow0_4, c5_pow4_4]; decide)⟩

private lemma a5_card_s3 : A5_s3.card = 2 := by
  simp only [A5_s3]
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  intro h
  have := congrArg (fun g : alternatingGroup (Fin 5) => g.val 0) h
  have hv : v1.val 0 = 1 := eval_v1p.1
  change (1 : alternatingGroup (Fin 5)).val 0 = v1.val 0 at this
  rw [hv] at this; exact absurd this (by decide)

private lemma a5_card_s2 : A5_s2.card = 2 := by
  simp only [A5_s2]
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  intro h
  have := congrArg (fun g : alternatingGroup (Fin 5) => g.val 0) h
  have hv : v2.val 0 = 2 := eval_v2p.1
  change (1 : alternatingGroup (Fin 5)).val 0 = v2.val 0 at this
  rw [hv] at this; exact absurd this (by decide)

private lemma a5_card_s1 : A5_s1.card = 3 := by
  have ne_of_val0 : ∀ {x y : alternatingGroup (Fin 5)}, x.val 0 ≠ y.val 0 → x ≠ y :=
    fun h heq => h (congrArg (fun g : alternatingGroup (Fin 5) => g.val 0) heq)
  simp only [A5_s1]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact ne_of_val0 (by rw [c3_pow1_0, c3_pow2_0]; decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_val0 (by rw [c3_pow0_0, c3_pow1_0]; decide),
           ne_of_val0 (by rw [c3_pow0_0, c3_pow2_0]; decide)⟩

private lemma factorization_60 :
    (60 : ℕ).factorization = Finsupp.single 2 2 + (Finsupp.single 3 1 + Finsupp.single 5 1) := by
  rw [show (60 : ℕ) = 2 ^ 2 * (3 * 5) by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization Nat.prime_three,
      Nat.Prime.factorization (by norm_num : Nat.Prime 5)]

private lemma factorization_sum_60 :
    (60 : ℕ).factorization.sum (fun p β => β * p) = 12 := by
  rw [factorization_60]
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; ring)]
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; ring)]
  simp [Finsupp.sum_single_index]

private theorem a5_has_mls :
    ∃ α : List (Finset (alternatingGroup (Fin 5))),
      OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum =
        (Nat.card (alternatingGroup (Fin 5))).factorization.sum (fun p β => β * p) := by
  refine ⟨[A5_s4, A5_s3, A5_s2, A5_s1], ?_, ?_⟩
  · intro g
    obtain ⟨a4, ha4, hg4⟩ := s4_eval4_surj (g.val 4)
    have h4 : (a4⁻¹ * g).val 4 = 4 := by
      have : a4.val ((a4⁻¹ * g).val 4) = a4.val 4 := by
        change (a4 * (a4⁻¹ * g)).val 4 = a4.val 4
        simp [hg4]
      exact a4.val.injective this
    have h3ne4 : (a4⁻¹ * g).val 3 ≠ 4 := fun h =>
      absurd ((a4⁻¹ * g).val.injective (h.trans h4.symm)) (by decide)
    obtain ⟨a3, ha3, a2, ha2, hg3⟩ := s32_eval3_surj ((a4⁻¹ * g).val 3) h3ne4
    set k := (a3 * a2)⁻¹ * (a4⁻¹ * g)
    have hk4 : k.val 4 = 4 := by
      have h32_4 : (a3 * a2).val 4 = 4 := by
        change a3.val (a2.val 4) = 4
        rw [fix4_of_mem_s2 ha2, fix4_of_mem_s3 ha3]
      have hcancel : (a3 * a2) * k = a4⁻¹ * g := mul_inv_cancel_left (a3 * a2) (a4⁻¹ * g)
      have : (a3 * a2).val (k.val 4) = (a3 * a2).val 4 := by
        change ((a3 * a2) * k).val 4 = (a3 * a2).val 4
        rw [hcancel, h4, h32_4]
      exact (a3 * a2).val.injective this
    have hk3 : k.val 3 = 3 := by
      have hcancel : (a3 * a2) * k = a4⁻¹ * g := mul_inv_cancel_left (a3 * a2) (a4⁻¹ * g)
      have : (a3 * a2).val (k.val 3) = (a3 * a2).val 3 := by
        change ((a3 * a2) * k).val 3 = (a3 * a2).val 3
        rw [hcancel, hg3]
      exact (a3 * a2).val.injective this
    have hk_mem : k ∈ A5_s1 := perm_eq_mem_s1 k hk3 hk4
    refine ⟨[a4, a3, a2, k], ⟨?_, ?_⟩, ?_⟩
    · exact List.Forall₂.cons ha4
        (List.Forall₂.cons ha3 (List.Forall₂.cons ha2 (List.Forall₂.cons hk_mem List.Forall₂.nil)))
    · simp only [List.prod_cons, List.prod_nil, mul_one, k]
      group
    · rintro l ⟨hl, hprod⟩
      cases hl with
      | cons hb4 hl => cases hl with
        | cons hb3 hl => cases hl with
          | cons hb2 hl => cases hl with
            | cons hb1 hl => cases hl with
              | nil =>
                rename_i b4 b3 b2 b1
                simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
                have hb4_eq : b4 = a4 := s4_eval4_inj hb4 ha4 (by
                  have h1 : (b4 * (b3 * (b2 * b1))).val 4 = b4.val 4 := by
                    change b4.val (b3.val (b2.val (b1.val 4))) = b4.val 4
                    rw [fix4_of_mem_s1 hb1, fix4_of_mem_s2 hb2, fix4_of_mem_s3 hb3]
                  have hmul : b4 * (b3 * (b2 * b1)) = g := by simpa [mul_assoc] using hprod
                  rw [← h1, hmul, hg4])
                rw [hb4_eq] at hprod
                have hprod' : (b3 * b2) * b1 = a4⁻¹ * g := by
                  have h := congrArg (a4⁻¹ * ·) hprod
                  simpa [mul_assoc] using h
                have h32_eq : b3 = a3 ∧ b2 = a2 := s32_eval3_inj hb3 ha3 hb2 ha2 (by
                  have h1 : ((b3 * b2) * b1).val 3 = (b3 * b2).val 3 := by
                    change (b3 * b2).val (b1.val 3) = (b3 * b2).val 3
                    rw [fix3_of_mem_s1 hb1]
                  rw [← h1, hprod', hg3])
                rcases h32_eq with ⟨hb3_eq, hb2_eq⟩
                rw [hb3_eq, hb2_eq] at hprod'
                have hb1_eq : b1 = k := by
                  have h := congrArg ((a3 * a2)⁻¹ * ·) hprod'
                  simpa [k, mul_assoc] using h
                rw [hb4_eq, hb3_eq, hb2_eq, hb1_eq]
  · have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    rw [hcard, factorization_sum_60]
    simp [a5_card_s4, a5_card_s3, a5_card_s2, a5_card_s1]

private lemma list_map_prod {G H : Type} [Group G] [Group H] (f : G →* H) (l : List G) :
    (l.map f).prod = f l.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma mls_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hH : ∃ α : List (Finset H), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card H).factorization.sum (fun p β => β * p)) :
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  obtain ⟨α, hls, hlen⟩ := hH
  let emb : H ↪ G := ⟨e.symm, e.symm.injective⟩
  refine ⟨α.map (Finset.map emb), ?_, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, hprod⟩, huniq⟩ := hls (e g)
    refine ⟨l.map e.symm, ⟨?_, ?_⟩, ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hl.imp ?_
      intro a A ha
      exact Finset.mem_map_of_mem emb ha
    · change (l.map e.symm.toMonoidHom).prod = g
      rw [list_map_prod e.symm.toMonoidHom, hprod]
      exact e.symm_apply_apply g
    · intro l' ⟨hl', hprod'⟩
      have hl'' : List.Forall₂ (fun a A => a ∈ A) (l'.map e) α := by
        rw [List.forall₂_map_left_iff]
        rw [List.forall₂_map_right_iff] at hl'
        refine hl'.imp ?_
        intro b A hb
        rw [Finset.mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        simpa [emb] using ha
      have hprod'' : (l'.map e).prod = e g := by
        change (l'.map e.toMonoidHom).prod = e g
        rw [list_map_prod e.toMonoidHom, hprod']
        rfl
      have heq : l'.map e = l := huniq (l'.map e) ⟨hl'', hprod''⟩
      calc l' = (l'.map e).map e.symm := by simp [List.map_map]
        _ = l.map e.symm := by rw [heq]
  · rw [Nat.card_congr e.toEquiv, ← hlen]
    simp [List.map_map, Function.comp_def, Finset.card_map]

/-! ### Part 2: Classification of non-abelian simple groups of order ≤ 100 -/

private lemma not_isMulCommutative_of_not_isSolvable {G : Type} [Group G]
    (h : ¬ Group.IsSolvable G) : ¬ IsMulCommutative G := by
  intro hc
  letI : CommGroup G := { ‹Group G› with mul_comm := hc.is_comm.comm }
  exact h inferInstance

private lemma isSimpleGroup_not_card_eq_prime_pow {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) {p k : ℕ} (hp : p.Prime) :
    Nat.card S ≠ p ^ k := by
  intro hcard
  haveI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hnt : Nontrivial (Subgroup.center S) := IsPGroup.center_nontrivial hP
  have hne_bot : Subgroup.center S ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).mp hnt
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with h | h
  · exact hne_bot h
  · apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := h.symm ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

private lemma faithful_action_on_cosets {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    ∃ f : S →* Perm (S ⧸ H), Function.Injective f := by
  let f := MulAction.toPermHom S (S ⧸ H)
  refine ⟨f, ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with h | h
  · exact h
  · exfalso; apply hH
    ext g
    simp only [Subgroup.mem_top, iff_true]
    have hg : g ∈ f.ker := h.symm ▸ Subgroup.mem_top g
    have hact : (QuotientGroup.mk g : S ⧸ H) = (QuotientGroup.mk 1 : S ⧸ H) := by
      have h1 : f g (QuotientGroup.mk 1 : S ⧸ H) = (QuotientGroup.mk 1 : S ⧸ H) := by
        rw [MonoidHom.mem_ker.mp hg]; rfl
      have h2 : f g (QuotientGroup.mk 1 : S ⧸ H) = (QuotientGroup.mk (g * 1) : S ⧸ H) := rfl
      simpa [mul_one] using h2.symm.trans h1
    have hinv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hact
    simpa using H.inv_mem hinv

private lemma card_dvd_factorial_index {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Nat.card S ∣ H.index.factorial := by
  classical
  obtain ⟨f, hf⟩ := faithful_action_on_cosets H hH
  have hdvd : Nat.card S ∣ Nat.card (Perm (S ⧸ H)) :=
    Subgroup.card_dvd_of_injective f hf
  have hperm : Nat.card (Perm (S ⧸ H)) = H.index.factorial := by
    haveI := Fintype.ofFinite (S ⧸ H)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  rwa [← hperm]

private lemma sylow_card_gt_one {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    1 < Nat.card (Sylow p S) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hle
  push_neg at hle
  haveI : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hnorm : (P : Subgroup S).Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup S) hnorm with h | h
  · have hcP : Nat.card (P : Subgroup S) = p ^ (Nat.card S).factorization p :=
      P.card_eq_multiplicity
    have hpos : 0 < (Nat.card S).factorization p :=
      hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
    have h1 : Nat.card (P : Subgroup S) = 1 := by
      rw [h]; exact Subgroup.card_bot
    rw [hcP] at h1
    have : 1 < p ^ (Nat.card S).factorization p :=
      Nat.one_lt_pow hpos.ne' hp.one_lt
    omega
  · have hcP : Nat.card (P : Subgroup S) = p ^ (Nat.card S).factorization p :=
      P.card_eq_multiplicity
    have hcard : Nat.card S = p ^ (Nat.card S).factorization p := by
      rw [← hcP, h, Subgroup.card_top]
    exact isSimpleGroup_not_card_eq_prime_pow hnc hp hcard

private lemma sylow_div_dvd {S : Type} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) :
    Nat.card (Sylow p S) ∣ Nat.card S / p ^ (Nat.card S).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have h1 : Nat.card (Sylow p S) ∣ (P : Subgroup S).index := P.card_dvd_index
  have h2 : (P : Subgroup S).index * Nat.card (P : Subgroup S) = Nat.card S :=
    Subgroup.index_mul_card _
  rw [P.card_eq_multiplicity] at h2
  have hpos : 0 < p ^ (Nat.card S).factorization p := pow_pos hp.pos _
  have hidx : (P : Subgroup S).index = Nat.card S / p ^ (Nat.card S).factorization p :=
    (Nat.div_eq_of_eq_mul_left hpos h2.symm).symm
  rwa [← hidx]

private lemma sylow_card_dvd_factorial {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    Nat.card S ∣ (Nat.card (Sylow p S)).factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hgt : 1 < Nat.card (Sylow p S) := sylow_card_gt_one hnc hp hdvd
  let N := Subgroup.normalizer (P : Set S)
  have hidx : N.index = Nat.card (Sylow p S) := P.card_eq_index_normalizer.symm
  have hne : N ≠ ⊤ := by
    intro ht
    rw [ht, Subgroup.index_top] at hidx
    omega
  rw [← hidx]
  exact card_dvd_factorial_index N hne

private lemma sign_fixed_point_free_involution {α : Type} [Fintype α] [DecidableEq α]
    (f : Perm α) (hinv : f * f = 1) (hfpf : ∀ x, f x ≠ x) :
    ∃ m : ℕ, Fintype.card α = 2 * m ∧ Perm.sign f = (-1 : ℤˣ) ^ m := by
  have hmem : ∀ c ∈ f.cycleType, c = 2 := by
    intro c hc
    rw [Perm.cycleType_def] at hc
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hc
    have hσ' := Perm.mem_cycleFactorsFinset_iff.mp hσ
    have hge2 : 2 ≤ σ.support.card := hσ'.1.two_le_card_support
    have hσ2 : σ * σ = 1 := by
      ext x
      by_cases hx : x ∈ σ.support
      · have hfx : f x = σ x := (hσ'.2 x hx).symm
        have hfx_mem : σ x ∈ σ.support := by
          rw [Perm.mem_support] at hx ⊢
          intro h; exact hx (σ.injective h)
        have hffx : f (f x) = σ (σ x) := by
          rw [hfx, (hσ'.2 (σ x) hfx_mem).symm]
        have : (f * f) x = x := by rw [hinv]; rfl
        exact hffx.symm.trans this
      · rw [Perm.notMem_support] at hx
        simp [Perm.mul_apply, hx]
    have hord_dvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using hσ2)
    have hord_eq : orderOf σ = σ.support.card := hσ'.1.orderOf
    rw [hord_eq] at hord_dvd
    exact le_antisymm (Nat.le_of_dvd (by decide) hord_dvd) hge2
  have hsum : f.cycleType.sum = 2 * f.cycleType.card := by
    rw [show f.cycleType = Multiset.replicate f.cycleType.card 2 from
      Multiset.eq_replicate.mpr ⟨rfl, hmem⟩]
    simp [mul_comm]
  have hsupp : f.support = Finset.univ := by
    ext x; simp [Perm.mem_support, hfpf x]
  have hcard : Fintype.card α = 2 * f.cycleType.card := by
    rw [← Finset.card_univ, ← hsupp, ← Perm.sum_cycleType, hsum]
  refine ⟨f.cycleType.card, hcard, ?_⟩
  rw [Perm.sign_of_cycleType, hsum, pow_add, pow_mul]
  norm_num

private lemma card_mod_four_ne_two_of_isSimpleGroup {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hgt2 : 2 < Nat.card S) :
    Nat.card S % 4 ≠ 2 := by
  classical
  haveI := Fintype.ofFinite S
  intro hmod
  have h2dvd : 2 ∣ Nat.card S := by omega
  have h2dvd' : 2 ∣ Fintype.card S := by simpa [Nat.card_eq_fintype_card] using h2dvd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2dvd'
  let ψ : S →* ℤˣ := Perm.sign.comp (MulAction.toPermHom S S)
  let f : Perm S := MulAction.toPermHom S S g
  have hinv : f * f = 1 := by
    have hgg : g * g = 1 := by
      have hp := pow_orderOf_eq_one g
      rw [hg, sq] at hp
      exact hp
    change MulAction.toPermHom S S g * MulAction.toPermHom S S g = 1
    rw [← map_mul, hgg, map_one]
  have hfpf : ∀ x : S, f x ≠ x := by
    intro x hx
    change g * x = x at hx
    have : g = 1 := mul_right_cancel (hx.trans (one_mul x).symm)
    rw [this, orderOf_one] at hg
    exact absurd hg (by decide)
  obtain ⟨m, hm_card, hsign⟩ := sign_fixed_point_free_involution f hinv hfpf
  have hm_odd : Odd m := by
    have : Nat.card S = 2 * m := by simpa [Nat.card_eq_fintype_card] using hm_card
    refine ⟨m / 2, ?_⟩; omega
  have hψg : ψ g = -1 := by
    change Perm.sign f = -1
    rw [hsign, hm_odd.neg_one_pow]
  have hne_top : ψ.ker ≠ ⊤ := by
    intro ht
    have : g ∈ ψ.ker := ht.symm ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker, hψg] at this
    exact absurd this (by decide)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
  · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    have hle : Nat.card S ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hinj
    have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  · exact hne_top htop

/-! ### Decidable elimination of orders `≤ 100` except `56` and `60` -/

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

private def stripPow : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, p => if 1 < p && n % p == 0 then stripPow fuel (n / p) p else n

private lemma stripPow_eq_div (p : ℕ) (hp : p.Prime) :
    ∀ fuel n : ℕ, 0 < n → n ≤ fuel → stripPow fuel n p = n / p ^ n.factorization p := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    simp only [stripPow]
    by_cases hdiv : p ∣ n
    · have hcond : (1 < p && n % p == 0) = true := by
        simp [hp.one_lt, Nat.mod_eq_zero_of_dvd hdiv]
      rw [if_pos hcond]
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdiv) hp.pos
      have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
      rw [ih (n / p) hpos (by omega)]
      have hfac : n.factorization p = (n / p).factorization p + 1 := by
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdiv
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hpos.ne', Finsupp.add_apply,
            hp.factorization_self, add_comm]
      rw [hfac, pow_succ', ← Nat.div_div_eq_div_mul]
    · have hcond : (1 < p && n % p == 0) = false := by
        have hne : n % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        simp [hne]
      rw [if_neg (by simp [hcond])]
      have hfac : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
      simp [hfac]

private def factMod (n k : ℕ) : Bool :=
  (List.range k).foldl (fun acc i => (acc * (i + 1)) % n) 1 == 0

private lemma factMod_of_dvd {n k : ℕ} (hgt1 : 1 < n) (hdvd : n ∣ k.factorial) :
    factMod n k = true := by
  simp only [factMod, beq_iff_eq]
  have hfold : ∀ m, (List.range m).foldl (fun acc i => (acc * (i + 1)) % n) 1 =
      m.factorial % n := by
    intro m
    induction m with
    | zero => simp [Nat.mod_eq_of_lt hgt1]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rw [Nat.factorial_succ, mul_comm (m + 1), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hfold]
  exact Nat.mod_eq_zero_of_dvd hdvd

private def isPPowB (n : ℕ) : Bool :=
  (List.range (n + 1)).any fun p =>
    isPrimeB p && (List.range 8).any (fun k => n == p ^ k)

private def candOk (n : ℕ) : Bool :=
  if n ≤ 2 then false
  else if isPPowB n then false
  else if n % 4 == 2 then false
  else
    ((List.range (n + 1)).filter (fun p => isPrimeB p && n % p == 0)).all fun p =>
      let m := stripPow n n p
      (List.range (m + 1)).any fun k =>
        1 < k && k % p == 1 && m % k == 0 && factMod n k

private def checkRange (lo cnt : ℕ) : Bool :=
  (List.range cnt).all (fun i => let n := lo + i; !candOk n || n == 56 || n == 60)

private lemma chk0 : checkRange 0 11 = true := by decide
private lemma chk1 : checkRange 11 10 = true := by decide
private lemma chk2 : checkRange 21 10 = true := by decide
private lemma chk3 : checkRange 31 10 = true := by decide
private lemma chk4 : checkRange 41 10 = true := by decide
private lemma chk5 : checkRange 51 10 = true := by decide
private lemma chk6 : checkRange 61 10 = true := by decide
private lemma chk7 : checkRange 71 10 = true := by decide
private lemma chk8 : checkRange 81 10 = true := by decide
private lemma chk9 : checkRange 91 10 = true := by decide

private lemma only_56_or_60_aux :
    ∀ n : ℕ, n ≤ 100 → candOk n = true → n = 56 ∨ n = 60 := by
  intro n hn hc
  have apply_chk : ∀ lo cnt, checkRange lo cnt = true → lo ≤ n → n < lo + cnt → n = 56 ∨ n = 60 := by
    intro lo cnt hchk hlo hhi
    have := List.all_eq_true.mp hchk (n - lo) (List.mem_range.mpr (by omega))
    have heq : lo + (n - lo) = n := by omega
    simp only [heq, hc, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  by_cases h0 : n < 11
  · exact apply_chk 0 11 chk0 (by omega) h0
  by_cases h1 : n < 21
  · exact apply_chk 11 10 chk1 (by omega) h1
  by_cases h2 : n < 31
  · exact apply_chk 21 10 chk2 (by omega) h2
  by_cases h3 : n < 41
  · exact apply_chk 31 10 chk3 (by omega) h3
  by_cases h4 : n < 51
  · exact apply_chk 41 10 chk4 (by omega) h4
  by_cases h5 : n < 61
  · exact apply_chk 51 10 chk5 (by omega) h5
  by_cases h6 : n < 71
  · exact apply_chk 61 10 chk6 (by omega) h6
  by_cases h7 : n < 81
  · exact apply_chk 71 10 chk7 (by omega) h7
  by_cases h8 : n < 91
  · exact apply_chk 81 10 chk8 (by omega) h8
  exact apply_chk 91 10 chk9 (by omega) (by omega)

private lemma prime_of_isPrimeB {p : ℕ} (hpb : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at hpb
  refine Nat.prime_def_lt.mpr ⟨hpb.1, fun m hm hmdvd => ?_⟩
  by_contra hm1
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hmdvd; have := hpb.1; omega
  have hmod := hpb.2 m hm
  rcases hmod with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hmdvd)

private lemma card_eq_56_or_60_of_isSimpleGroup {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) (hle : Nat.card S ≤ 100) :
    Nat.card S = 56 ∨ Nat.card S = 60 := by
  apply only_56_or_60_aux (Nat.card S) hle
  set n := Nat.card S with hn_def
  have hn_pos : 0 < n := Nat.card_pos
  have hn_gt2 : 2 < n := by
    by_contra h
    push Not at h
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with h1 | h2
    · haveI : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact hnc (isCyclic_of_prime_card h2).isMulCommutative
  have hnot_ppow : isPPowB n = false := by
    cases hpb : isPPowB n with
    | false => rfl
    | true =>
      exfalso
      simp only [isPPowB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hpb
      obtain ⟨p, _, hpB, k, _, hpow⟩ := hpb
      exact isSimpleGroup_not_card_eq_prime_pow hnc (prime_of_isPrimeB hpB) hpow
  have hnot_2mod4 : (n % 4 == 2) = false := by
    have hne := card_mod_four_ne_two_of_isSimpleGroup (S := S) hn_gt2
    simp [hn_def, hne]
  unfold candOk
  rw [if_neg (by omega), if_neg (by simp [hnot_ppow]), if_neg (by simp [hnot_2mod4])]
  rw [List.all_eq_true]
  intro p hp_mem
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hp_mem
  obtain ⟨_, hpb, hp_mod⟩ := hp_mem
  have hp : p.Prime := prime_of_isPrimeB hpb
  have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hp_mod
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [stripPow_eq_div p hp n n hn_pos le_rfl]
  rw [List.any_eq_true]
  let k := Nat.card (Sylow p S)
  have hk_gt1 : 1 < k := sylow_card_gt_one hnc hp hdvd
  have hk_dvd : k ∣ n / p ^ n.factorization p := sylow_div_dvd hp
  have hm_pos : 0 < n / p ^ n.factorization p := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
    · exact pow_pos hp.pos _
  have hk_le : k ≤ n / p ^ n.factorization p := Nat.le_of_dvd hm_pos hk_dvd
  have hk_mod : k % p = 1 := by
    have h := card_sylow_modEq_one p S
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h
  have hk_fact : n ∣ k.factorial := sylow_card_dvd_factorial hnc hp hdvd
  refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
  simp [hk_gt1, hk_mod, Nat.mod_eq_zero_of_dvd hk_dvd, factMod_of_dvd (by omega) hk_fact]

private lemma sylow_disjoint_of_prime_card {S : Type} [Group S] [Finite S] {p : ℕ}
    [Fact p.Prime] {P Q : Sylow p S} (hP : Nat.card (P : Subgroup S) = p) (hne : P ≠ Q) :
    ∀ x : S, x ∈ (P : Subgroup S) → x ∈ (Q : Subgroup S) → x = 1 := by
  intro x hxP hxQ
  have hQ : Nat.card (Q : Subgroup S) = p := by
    rw [Q.card_eq_multiplicity, ← P.card_eq_multiplicity, hP]
  let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
  have hdvd : Nat.card I ∣ p := by
    rw [← hP]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd (Nat.card I) hdvd with h1 | hp
  · haveI : Subsingleton I := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have h := Subsingleton.elim (⟨x, hxP, hxQ⟩ : I) ⟨1, one_mem _, one_mem _⟩
    exact congrArg Subtype.val h
  · exfalso; apply hne
    have hIP : I = (P : Subgroup S) := Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have hIQ : I = (Q : Subgroup S) := Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    exact Sylow.ext (hIP.symm.trans hIQ)

private lemma count_sylow_prime_elements {S : Type} [Group S] [Finite S] {p : ℕ}
    [Fact p.Prime] (hP : ∀ P : Sylow p S, Nat.card (P : Subgroup S) = p) :
    ∃ T : Finset S, T.card = Nat.card (Sylow p S) * (p - 1) ∧
      ∀ x ∈ T, orderOf x = p := by
  classical
  haveI := Fintype.ofFinite S
  haveI := Fintype.ofFinite (Sylow p S)
  let s (P : Sylow p S) : Finset S := (Finset.univ.filter (· ∈ (P : Subgroup S))).erase 1
  let T : Finset S := Finset.univ.biUnion s
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p S))) s := by
    intro P _ Q _ hne
    change Disjoint (s P) (s Q)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
    exact hxP.1 (sylow_disjoint_of_prime_card (hP P) hne x hxP.2 hxQ.2)
  have hscard : ∀ P : Sylow p S, (s P).card = p - 1 := by
    intro P
    have h1 : (1 : S) ∈ Finset.univ.filter (· ∈ (P : Subgroup S)) := by simp
    rw [Finset.card_erase_of_mem h1]
    have hcard : (Finset.univ.filter (· ∈ (P : Subgroup S))).card = Nat.card (P : Subgroup S) := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (· ∈ (P : Subgroup S))).symm
    rw [hcard, hP P]
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    simp [hscard, Nat.card_eq_fintype_card]
  · intro x hx
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, s, Finset.mem_erase,
      Finset.mem_filter] at hx
    obtain ⟨P, hne1, hxP⟩ := hx
    have hord_dvd : orderOf x ∣ p := by
      have hsub : orderOf (⟨x, hxP⟩ : (P : Subgroup S)) ∣ Nat.card (P : Subgroup S) :=
        orderOf_dvd_natCard _
      rw [hP P] at hsub
      simpa [Subgroup.orderOf_mk] using hsub
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd (orderOf x) hord_dvd with h1 | hp
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact hp

private lemma card_ne_56_of_isSimpleGroup {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) :
    Nat.card S ≠ 56 := by
  classical
  haveI := Fintype.ofFinite S
  intro h56
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac56 : (56 : ℕ).factorization = Finsupp.single 2 3 + Finsupp.single 7 1 := by
    rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num,
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization (by norm_num : Nat.Prime 7)]
  have hfac7 : (56 : ℕ).factorization 7 = 1 := by rw [hfac56]; simp
  have hfac2 : (56 : ℕ).factorization 2 = 3 := by rw [hfac56]; simp
  have h7gt : 1 < Nat.card (Sylow 7 S) := sylow_card_gt_one hnc (by norm_num) (by omega)
  have h7dvd : Nat.card (Sylow 7 S) ∣ 8 := by
    have h := sylow_div_dvd (S := S) (p := 7) (by norm_num)
    rw [h56, hfac7] at h
    exact h
  have h7mod : Nat.card (Sylow 7 S) % 7 = 1 := by
    simpa [Nat.ModEq] using card_sylow_modEq_one 7 S
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hle : Nat.card (Sylow 7 S) ≤ 8 := Nat.le_of_dvd (by decide) h7dvd
    omega
  obtain ⟨T, hTcard, hTord⟩ := count_sylow_prime_elements (S := S) (p := 7) (fun P => by
    rw [P.card_eq_multiplicity, h56, hfac7]; norm_num)
  rw [h7eq] at hTcard
  have h2gt : 1 < Nat.card (Sylow 2 S) := sylow_card_gt_one hnc Nat.prime_two (by omega)
  haveI : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp h2gt
  obtain ⟨Q1, Q2, hne⟩ := exists_pair_ne (Sylow 2 S)
  let F1 := Finset.univ.filter (· ∈ (Q1 : Subgroup S))
  let F2 := Finset.univ.filter (· ∈ (Q2 : Subgroup S))
  have hF1 : F1.card = 8 := by
    change (Finset.univ.filter (· ∈ (Q1 : Subgroup S))).card = 8
    rw [show (Finset.univ.filter (· ∈ (Q1 : Subgroup S))).card = Nat.card (Q1 : Subgroup S) from
      by rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm]
    rw [Q1.card_eq_multiplicity, h56, hfac2]; norm_num
  have hF2 : F2.card = 8 := by
    change (Finset.univ.filter (· ∈ (Q2 : Subgroup S))).card = 8
    rw [show (Finset.univ.filter (· ∈ (Q2 : Subgroup S))).card = Nat.card (Q2 : Subgroup S) from
      by rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm]
    rw [Q2.card_eq_multiplicity, h56, hfac2]; norm_num
  have hdisj : Disjoint (F1 ∪ F2) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hord7 : orderOf x = 7 := hTord x hxT
    have hord_dvd8 : orderOf x ∣ 8 := by
      simp only [Finset.mem_union, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with hx1 | hx2
      · have := orderOf_dvd_natCard (⟨x, hx1⟩ : (Q1 : Subgroup S))
        rw [Q1.card_eq_multiplicity, h56, hfac2] at this
        simpa [Subgroup.orderOf_mk] using this
      · have := orderOf_dvd_natCard (⟨x, hx2⟩ : (Q2 : Subgroup S))
        rw [Q2.card_eq_multiplicity, h56, hfac2] at this
        simpa [Subgroup.orderOf_mk] using this
    rw [hord7] at hord_dvd8
    exact absurd hord_dvd8 (by decide)
  have hunion_le : (F1 ∪ F2).card ≤ 8 := by
    have htot := Finset.card_le_univ (F1 ∪ F2 ∪ T)
    rw [Finset.card_union_of_disjoint hdisj] at htot
    rw [show Fintype.card S = 56 by simpa [Nat.card_eq_fintype_card] using h56] at htot
    omega
  have hsub1 : F1 = F1 ∪ F2 :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have hleQ : (Q2 : Subgroup S) ≤ (Q1 : Subgroup S) := by
    intro x hx
    have : x ∈ F1 ∪ F2 := Finset.mem_union_right _ (by simp [F2, hx])
    rw [← hsub1] at this
    simpa [F1] using this
  have hQeq : (Q2 : Subgroup S) = (Q1 : Subgroup S) :=
    Subgroup.eq_of_le_of_card_ge hleQ (by
      rw [Q1.card_eq_multiplicity, Q2.card_eq_multiplicity])
  exact hne (Sylow.ext hQeq.symm)

private lemma mulEquiv_A5_of_simple_60 {S : Type} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) (h60 : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  haveI := Fintype.ofFinite S
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hfac2 : (60 : ℕ).factorization 2 = 2 := by rw [factorization_60]; simp
  have hfac3 : (60 : ℕ).factorization 3 = 1 := by rw [factorization_60]; simp
  have hfac5 : (60 : ℕ).factorization 5 = 1 := by rw [factorization_60]; simp
  -- Step 1: Produce a subgroup H of index 5
  have hH : ∃ H : Subgroup S, H.index = 5 := by
    have h2gt : 1 < Nat.card (Sylow 2 S) := sylow_card_gt_one hnc Nat.prime_two (by omega)
    have h2dvd : Nat.card (Sylow 2 S) ∣ 15 := by
      have h := sylow_div_dvd (S := S) (p := 2) Nat.prime_two
      rw [h60, hfac2] at h; exact h
    have h2mod : Nat.card (Sylow 2 S) % 2 = 1 := by
      simpa [Nat.ModEq] using card_sylow_modEq_one 2 S
    have h2ne3 : Nat.card (Sylow 2 S) ≠ 3 := by
      intro h3
      have := sylow_card_dvd_factorial hnc Nat.prime_two (by omega)
      rw [h60, h3] at this
      exact absurd this (by decide)
    have h2cases : Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
      have hle : Nat.card (Sylow 2 S) ≤ 15 := Nat.le_of_dvd (by decide) h2dvd
      interval_cases hn : Nat.card (Sylow 2 S) <;> simp_all
    rcases h2cases with h2_5 | h2_15
    · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact ⟨Subgroup.normalizer (P : Set S), by rw [← P.card_eq_index_normalizer, h2_5]⟩
    · -- Count elements of orders 5 and 3
      have h5gt : 1 < Nat.card (Sylow 5 S) := sylow_card_gt_one hnc (by norm_num) (by omega)
      have h5dvd : Nat.card (Sylow 5 S) ∣ 12 := by
        have h := sylow_div_dvd (S := S) (p := 5) (by norm_num)
        rw [h60, hfac5] at h; exact h
      have h5mod : Nat.card (Sylow 5 S) % 5 = 1 := by
        simpa [Nat.ModEq] using card_sylow_modEq_one 5 S
      have h5eq : Nat.card (Sylow 5 S) = 6 := by
        have hle : Nat.card (Sylow 5 S) ≤ 12 := Nat.le_of_dvd (by decide) h5dvd
        interval_cases hn : Nat.card (Sylow 5 S) <;> simp_all
      have h3gt : 1 < Nat.card (Sylow 3 S) := sylow_card_gt_one hnc Nat.prime_three (by omega)
      have h3dvd : Nat.card (Sylow 3 S) ∣ 20 := by
        have h := sylow_div_dvd (S := S) (p := 3) Nat.prime_three
        rw [h60, hfac3] at h; exact h
      have h3mod : Nat.card (Sylow 3 S) % 3 = 1 := by
        simpa [Nat.ModEq] using card_sylow_modEq_one 3 S
      have h3ne4 : Nat.card (Sylow 3 S) ≠ 4 := by
        intro h4
        have := sylow_card_dvd_factorial hnc Nat.prime_three (by omega)
        rw [h60, h4] at this
        exact absurd this (by decide)
      have h3eq : Nat.card (Sylow 3 S) = 10 := by
        have hle : Nat.card (Sylow 3 S) ≤ 20 := Nat.le_of_dvd (by decide) h3dvd
        interval_cases hn : Nat.card (Sylow 3 S) <;> simp_all
      obtain ⟨T5, hT5c, hT5o⟩ := count_sylow_prime_elements (S := S) (p := 5) (fun P => by
        rw [P.card_eq_multiplicity, h60, hfac5]; norm_num)
      obtain ⟨T3, hT3c, hT3o⟩ := count_sylow_prime_elements (S := S) (p := 3) (fun P => by
        rw [P.card_eq_multiplicity, h60, hfac3]; norm_num)
      rw [h5eq] at hT5c; rw [h3eq] at hT3c
      -- Find two distinct Sylow 2-subgroups sharing a non-identity element x
      have hshare : ∃ (P Q : Sylow 2 S) (x : S), P ≠ Q ∧ x ≠ 1 ∧
          x ∈ (P : Subgroup S) ∧ x ∈ (Q : Subgroup S) := by
        by_contra hno
        push_neg at hno
        haveI := Fintype.ofFinite (Sylow 2 S)
        let s (P : Sylow 2 S) : Finset S := (Finset.univ.filter (· ∈ (P : Subgroup S))).erase 1
        let T2 : Finset S := Finset.univ.biUnion s
        have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow 2 S))) s := by
          intro P _ Q _ hne
          change Disjoint (s P) (s Q)
          rw [Finset.disjoint_left]
          intro x hxP hxQ
          simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
          exact hno P Q x hne hxP.1 hxP.2 hxQ.2
        have hs2card : ∀ P : Sylow 2 S, (s P).card = 3 := by
          intro P
          have h1 : (1 : S) ∈ Finset.univ.filter (· ∈ (P : Subgroup S)) := by simp
          rw [Finset.card_erase_of_mem h1]
          have hc : (Finset.univ.filter (· ∈ (P : Subgroup S))).card = Nat.card (P : Subgroup S) := by
            rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
          rw [hc, P.card_eq_multiplicity, h60, hfac2]; norm_num
        have hT2c : T2.card = 45 := by
          rw [Finset.card_biUnion hdisj2]
          simp [hs2card, ← Nat.card_eq_fintype_card, h2_15]
        have hd53 : Disjoint T5 T3 := by
          rw [Finset.disjoint_left]
          intro x hx5 hx3
          have := (hT5o x hx5).symm.trans (hT3o x hx3)
          exact absurd this (by decide)
        have h2ord : ∀ x ∈ T2, orderOf x ∣ 4 := by
          intro x hx
          simp only [T2, Finset.mem_biUnion, Finset.mem_univ, true_and, s, Finset.mem_erase,
            Finset.mem_filter] at hx
          obtain ⟨P, _, hxP⟩ := hx
          have := orderOf_dvd_natCard (⟨x, hxP⟩ : (P : Subgroup S))
          rw [P.card_eq_multiplicity, h60, hfac2] at this
          simpa [Subgroup.orderOf_mk] using this
        have hd253 : Disjoint T2 (T5 ∪ T3) := by
          rw [Finset.disjoint_left]
          intro x hx2 hx53
          have hdvd4 := h2ord x hx2
          rw [Finset.mem_union] at hx53
          rcases hx53 with hx5 | hx3
          · rw [hT5o x hx5] at hdvd4; exact absurd hdvd4 (by decide)
          · rw [hT3o x hx3] at hdvd4; exact absurd hdvd4 (by decide)
        have htot := Finset.card_le_univ (T2 ∪ (T5 ∪ T3))
        rw [Finset.card_union_of_disjoint hd253, Finset.card_union_of_disjoint hd53,
            hT2c, hT5c, hT3c] at htot
        rw [show Fintype.card S = 60 by simpa [Nat.card_eq_fintype_card] using h60] at htot
        omega
      obtain ⟨P, Q, x, hPQ, hx1, hxP, hxQ⟩ := hshare
      let H : Subgroup S := Subgroup.centralizer {x}
      have hPcard : Nat.card (P : Subgroup S) = 2 ^ 2 := by
        rw [P.card_eq_multiplicity, h60, hfac2]
      have hQcard : Nat.card (Q : Subgroup S) = 2 ^ 2 := by
        rw [Q.card_eq_multiplicity, h60, hfac2]
      have hPcomm : IsMulCommutative (P : Subgroup S) :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
      have hQcomm : IsMulCommutative (Q : Subgroup S) :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq hQcard
      have hPH : (P : Subgroup S) ≤ H := by
        intro g hg
        rw [Subgroup.mem_centralizer_iff]
        intro y hy; rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hPcomm.is_comm.comm (⟨x, hxP⟩ : (P : Subgroup S)) ⟨g, hg⟩)
      have hQH : (Q : Subgroup S) ≤ H := by
        intro g hg
        rw [Subgroup.mem_centralizer_iff]
        intro y hy; rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hQcomm.is_comm.comm (⟨x, hxQ⟩ : (Q : Subgroup S)) ⟨g, hg⟩)
      have h4dvd : 4 ∣ Nat.card H := by
        have := Subgroup.card_dvd_of_le hPH
        rwa [hPcard] at this
      have h4lt : 4 < Nat.card H := by
        have hle : 4 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h4dvd
        by_contra h
        have h4eq : Nat.card H = 4 := by omega
        have hpeq : (P : Subgroup S) = H := Subgroup.eq_of_le_of_card_ge hPH (by omega)
        have hqeq : (Q : Subgroup S) = H := Subgroup.eq_of_le_of_card_ge hQH (by omega)
        exact hPQ (Sylow.ext (hpeq.trans hqeq.symm))
      have hHdvd : Nat.card H ∣ 60 := by
        have h := Subgroup.card_subgroup_dvd_card H
        rwa [h60] at h
      have hHne_top : H ≠ ⊤ := by
        intro ht
        have hxZ : x ∈ Subgroup.center S := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hg : g ∈ H := ht.symm ▸ Subgroup.mem_top g
          exact ((Subgroup.mem_centralizer_iff.mp hg) x rfl).symm
        have hne_bot : Subgroup.center S ≠ ⊥ := by
          intro hb; exact hx1 (Subgroup.mem_bot.mp (hb ▸ hxZ))
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hb | htop
        · exact hne_bot hb
        · exact hnc ⟨⟨fun a b =>
            (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top a) b).symm⟩⟩
      have hHne60 : Nat.card H ≠ 60 := by
        intro hc
        exact hHne_top (Subgroup.eq_top_of_card_eq H (by omega))
      have hHne20 : Nat.card H ≠ 20 := by
        intro hc
        have hidx3 : H.index = 3 := by
          have := H.index_mul_card; rw [hc, h60] at this; omega
        have hdvd := card_dvd_factorial_index H hHne_top
        rw [h60, hidx3] at hdvd
        exact absurd hdvd (by decide)
      have hH12 : Nat.card H = 12 := by
        have hle : Nat.card H ≤ 60 := Nat.le_of_dvd (by decide) hHdvd
        interval_cases hn : Nat.card H <;> simp_all
      refine ⟨H, ?_⟩
      have := H.index_mul_card; rw [hH12, h60] at this; omega
  -- Step 2: Act faithfully on S ⧸ H ≃ Fin 5 and land in alternatingGroup (Fin 5)
  obtain ⟨H, hidx5⟩ := hH
  have hHne : H ≠ ⊤ := by intro ht; rw [ht, Subgroup.index_top] at hidx5; omega
  obtain ⟨f, hf⟩ := faithful_action_on_cosets H hHne
  have hcard_q : Fintype.card (S ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx5
  let e : (S ⧸ H) ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_q
  let g : S →* Perm (Fin 5) := (Equiv.permCongrHom e).toMonoidHom.comp f
  have hg_inj : Function.Injective g := (Equiv.permCongr e).injective.comp hf
  have hg_even : ∀ s : S, g s ∈ alternatingGroup (Fin 5) := by
    let ψ : S →* ℤˣ := Perm.sign.comp g
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso
      have hle : Nat.card S ≤ Nat.card ℤˣ :=
        Nat.card_le_card_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).mp hbot)
      have hu : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    · intro s
      rw [Perm.mem_alternatingGroup]
      have hs : s ∈ ψ.ker := htop.symm ▸ Subgroup.mem_top s
      exact MonoidHom.mem_ker.mp hs
  let h : S →* alternatingGroup (Fin 5) := g.codRestrict (alternatingGroup (Fin 5)) hg_even
  have hh_inj : Function.Injective h := fun a b hab =>
    hg_inj (congrArg Subtype.val hab)
  have hcard_a5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hbij : Function.Bijective h := by
    refine (Fintype.bijective_iff_injective_and_card h).mpr ⟨hh_inj, ?_⟩
    simp only [← Nat.card_eq_fintype_card, h60, hcard_a5]
  exact ⟨MulEquiv.ofBijective h hbij⟩

/-! ### Part 3: Strong induction for `|G| ≤ 100` -/

private lemma isSolvable_of_card_lt_60 :
    ∀ n : ℕ, n < 60 → ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → Group.IsSolvable G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn G _ _ hcard
    by_cases hc : IsMulCommutative G
    · letI : CommGroup G := { ‹Group G› with mul_comm := hc.is_comm.comm }
      exact inferInstance
    · by_cases hsimp : IsSimpleGroup G
      · exfalso
        rcases card_eq_56_or_60_of_isSimpleGroup hc (by omega) with h56 | h60
        · exact card_ne_56_of_isSimpleGroup hc h56
        · omega
      · have hnt : Nontrivial G := by
          by_contra hsub
          haveI : Subsingleton G := not_nontrivial_iff_subsingleton.mp hsub
          exact hc ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
        have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
          by_contra hall
          push_neg at hall
          exact hsimp ⟨fun N hN => by
            by_cases h1 : N = ⊥
            · exact Or.inl h1
            · exact Or.inr (hall N hN h1)⟩
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hex
        haveI := hNnorm
        have hN_gt1 : 1 < Nat.card N := by
          haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
          exact Finite.one_lt_card
        have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
          have hpos : 0 < N.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
          have hne1 : N.index ≠ 1 := fun h1 => hNtop (Subgroup.index_eq_one.mp h1)
          change 1 < N.index; omega
        have hmul : Nat.card (G ⧸ N) * Nat.card N = n := by
          rw [← hcard]; exact N.index_mul_card
        have hsolN : Group.IsSolvable N := ih (Nat.card N) (by nlinarith) (by nlinarith) N rfl
        have hsolQ : Group.IsSolvable (G ⧸ N) :=
          ih (Nat.card (G ⧸ N)) (by nlinarith) (by nlinarith) (G ⧸ N) rfl
        haveI := hsolN; haveI := hsolQ
        exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by simp)

private lemma isSimpleGroup_of_not_isSolvable_le_100 {G : Type} [Group G] [Finite G]
    (hle : Nat.card G ≤ 100) (hns : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  haveI : Nontrivial G := by
    by_contra h
    haveI : Subsingleton G := not_nontrivial_iff_subsingleton.mp h
    exact hns inferInstance
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · by_cases htop : N = ⊤
    · exact Or.inr htop
    · exfalso
      haveI := hN
      have hN_gt1 : 1 < Nat.card N := by
        haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hbot
        exact Finite.one_lt_card
      have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
        have hne1 : N.index ≠ 1 := fun h1 => htop (Subgroup.index_eq_one.mp h1)
        have hpos : 0 < N.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
        change 1 < N.index; omega
      have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := N.index_mul_card
      have hsolN : Group.IsSolvable N := isSolvable_of_card_lt_60 (Nat.card N) (by nlinarith) N rfl
      have hsolQ : Group.IsSolvable (G ⧸ N) :=
        isSolvable_of_card_lt_60 (Nat.card (G ⧸ N)) (by nlinarith) (G ⧸ N) rfl
      haveI := hsolN; haveI := hsolQ
      exact hns (Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by simp))

end MLSAuxSmall

theorem OMA.solution : OMA.R_arxiv_1908_04125_R2_H2_R1.H1 := by
  intro G _ _ hle hns
  haveI : IsSimpleGroup G := MLSAuxSmall.isSimpleGroup_of_not_isSolvable_le_100 hle hns
  have hnc : ¬ IsMulCommutative G := MLSAuxSmall.not_isMulCommutative_of_not_isSolvable hns
  have h60 : Nat.card G = 60 := by
    rcases MLSAuxSmall.card_eq_56_or_60_of_isSimpleGroup hnc hle with h56 | h60
    · exact absurd h56 (MLSAuxSmall.card_ne_56_of_isSimpleGroup hnc)
    · exact h60
  obtain ⟨e⟩ := MLSAuxSmall.mulEquiv_A5_of_simple_60 hnc h60
  exact MLSAuxSmall.mls_of_mulEquiv e MLSAuxSmall.a5_has_mls
