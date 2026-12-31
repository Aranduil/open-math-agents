import OMAStatements.S_minc_wang_nonvanishing_hadamard_permanent

/-!
# Wang's problem via disjoint pairs of columns

-- Source: E. T. H. Wang (1974), Minc, Permanents, Problem 5
-- Credit: @iKzN

For each column pair, forget the order of its two assigned rows.
If the two local products differ, the two orientations cancel. If
they agree, retain the increasing orientation and extract a factor
of two. The proof below applies this operation to any subset of the
pairs of an involution. No division in a residue ring is needed.

H1 is the structural normalization. H2 asks for a pairing giving
unequal counts of positive and negative surviving assignments. The
pairing may depend on the normalized matrix. H2 is still open.
-/

namespace OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1

open Finset OMA.S_minc_wang_nonvanishing_hadamard_permanent

/-- Sign normalization preserves the squared permanent. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), 2 < n → IsHadamard A →
    4 ∣ n ∧ ∃ (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n), IsHadamard B ∧
      (∀ j, B z j = 1) ∧ (∀ i, B i z = 1) ∧ B.permanent ^ 2 = A.permanent ^ 2

/-- Count only compatible assignments of unordered row pairs to column pairs. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → 4 ∣ n →
  ∀ (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n), IsHadamard B →
    (∀ j, B z j = 1) → (∀ i, B i z = 1) →
    ∃ p : Fin n → Fin n, Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      let S := univ.filter (fun i => i < p i)
      let C := univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ i ∈ S, σ i < σ (p i) ∧
          B (σ i) i * B (σ (p i)) (p i) = B (σ (p i)) i * B (σ i) (p i))
      (C.filter (fun σ => (∏ i, B (σ i) i) = 1)).card ≠
        (C.filter (fun σ => (∏ i, B (σ i) i) = -1)).card

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)

private theorem local_swap (i j : Fin n) (hne : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    ∃ r : ℤ, (∏ k, B (σ k) k) = B (σ i) i * B (σ j) j * r ∧
      (∏ k, B ((σ * Equiv.swap i j) k) k) = B (σ j) i * B (σ i) j * r := by
  let U := (univ.erase i).erase j
  refine ⟨∏ k ∈ U, B (σ k) k, ?_, ?_⟩
  · rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hne.symm]), mul_assoc]
  · have eq : (∏ k ∈ U, B ((σ * Equiv.swap i j) k) k) = ∏ k ∈ U, B (σ k) k := by
      apply prod_congr rfl
      intro k hk
      obtain ⟨hj, hi, _⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ (univ : Finset (Fin n)) by
        simpa only [U, mem_erase] using hk
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hne.symm]), eq,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_assoc]

private theorem pair_sign (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    a * b = c * d ∨ a * b = -(c * d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

/-- Compress an arbitrary set of disjoint pairs, one at a time. -/
private theorem compress (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (p : Fin n → Fin n) (hp : Function.Involutive p)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, i < p i) :
    B.permanent = (2 : ℤ) ^ S.card *
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ i ∈ S, σ i < σ (p i) ∧
          B (σ i) i * B (σ (p i)) (p i) = B (σ (p i)) i * B (σ i) (p i)),
        ∏ i, B (σ i) i := by
  let ok := fun (σ : Equiv.Perm (Fin n)) (k : Fin n) =>
    σ k < σ (p k) ∧ B (σ k) k * B (σ (p k)) (p k) = B (σ (p k)) k * B (σ k) (p k)
  let F := fun (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) =>
    if ∀ k ∈ s, ok σ k then ∏ k, B (σ k) k else (0 : ℤ)
  rw [sum_filter]
  change B.permanent = 2 ^ S.card * ∑ σ, F S σ
  induction S using Finset.induction_on with
  | empty => simp [F, Matrix.permanent]
  | @insert i s hi ih =>
    have hlt := hS i (mem_insert_self i s)
    have hsub : ∀ k ∈ s, k < p k := fun k hk => hS k (mem_insert_of_mem hk)
    let e : Equiv.Perm (Fin n) := Equiv.swap i (p i)
    have step (σ : Equiv.Perm (Fin n)) :
        F s σ + F s (σ * e) = 2 * (F (insert i s) σ + F (insert i s) (σ * e)) := by
      have prior : (∀ k ∈ s, ok (σ * e) k) ↔ ∀ k ∈ s, ok σ k := by
        apply forall_congr'
        intro k
        apply forall_congr'
        intro hk
        have hkl := hsub k hk
        have ki : k ≠ i := ne_of_mem_of_not_mem hk hi
        have kj : k ≠ p i := by
          intro h
          rw [h, hp i] at hkl
          exact (not_lt_of_ge hlt.le) hkl
        have pi : p k ≠ i := by
          intro h
          apply kj
          rw [← h, hp k]
        have pj : p k ≠ p i := fun h => ki (hp.injective h)
        simp only [ok, e, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ki kj,
          Equiv.swap_apply_of_ne_of_ne pi pj]
      simp only [F, forall_mem_insert, prior]
      by_cases good : ∀ k ∈ s, ok σ k
      · simp only [eq_true good, and_true, if_true]
        obtain ⟨r, hr, hr'⟩ := local_swap B i (p i) hlt.ne σ
        have hrow := σ.injective.ne hlt.ne
        have hsign := pair_sign _ _ _ _ (hs (σ i) i) (hs (σ (p i)) (p i))
          (hs (σ (p i)) i) (hs (σ i) (p i))
        dsimp only [e]
        rw [hr, hr']
        simp only [ok, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        by_cases h : B (σ i) i * B (σ (p i)) (p i) = B (σ (p i)) i * B (σ i) (p i)
        · rcases lt_or_gt_of_ne hrow with hlt' | hlt' <;>
            simp [h, hlt', not_lt_of_ge hlt'.le] <;> ring
        · have hn := hsign.resolve_left h
          simp only [h, Ne.symm h, and_false, if_false]
          rw [hn]
          ring
      · simp [good]
    have eq (t : Finset (Fin n)) : (∑ σ, F t (σ * e)) = ∑ σ, F t σ :=
      (Group.mulRight_bijective e).sum_comp (F t)
    have both := sum_congr (s₁ := univ) rfl (fun σ _ => step σ)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, eq, eq] at both
    have single : (∑ σ, F s σ) = 2 * ∑ σ, F (insert i s) σ := by omega
    rw [ih hsub, single, card_insert_of_notMem hi, pow_succ, mul_assoc]

private theorem weight_sign (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (∏ i ∈ s, B (σ i) i) = 1 ∨ (∏ i ∈ s, B (σ i) i) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    rcases hs (σ i) i with h | h <;> rcases ih with g | g <;> simp [h, g]

private theorem imbalance (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (C : Finset (Equiv.Perm (Fin n))) :
    (∑ σ ∈ C, ∏ i, B (σ i) i) =
      ((C.filter (fun σ => (∏ i, B (σ i) i) = 1)).card : ℤ) -
      ((C.filter (fun σ => (∏ i, B (σ i) i) = -1)).card : ℤ) := by
  have count (x : ℤ) :
      ((C.filter (fun σ => (∏ i, B (σ i) i) = x)).card : ℤ) =
        ∑ σ ∈ C, if (∏ i, B (σ i) i) = x then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count, count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  rcases weight_sign B hs σ univ with h | h <;> simp [h]

theorem main : H1 → H2 → type_of% @OMA.S_minc_wang_nonvanishing_hadamard_permanent.main := by
  intro h₁ h₂ n A hn hA
  obtain ⟨hd, B, z, hB, hr, hc, heq⟩ := h₁ n A hn hA
  obtain ⟨p, hp, _, hcard⟩ := h₂ n (by omega) hd B z hB hr hc
  let S := univ.filter (fun i => i < p i)
  have hne : B.permanent ≠ 0 := by
    rw [compress B hB.1 p hp S (fun i hi => (mem_filter.mp hi).2), imbalance B hB.1]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (Int.ofNat_injective.ne hcard))
  intro h
  rw [h, zero_pow (by decide : 2 ≠ 0)] at heq
  exact pow_ne_zero 2 hne heq

end OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1
