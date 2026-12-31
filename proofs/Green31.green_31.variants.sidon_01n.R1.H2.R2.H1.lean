import OMAReductions.R_Green31_green_31_variants_sidon_01n_R1_H2_R2

/-!
Step Green31.green_31.variants.sidon_01n.R1.H2.R2.H1.
This proves the alteration bound in @chelindos-eng's reduction
https://github.com/lefttosolve2/open-math-agents/pull/343439 .
The almost-Sidon construction in H2 remains separate.

In the classical sampling argument, give vertex x inclusion probability
w x / q. Scale the expected number of retained vertices minus the expected
number of surviving edges by q^4. The resulting integer score is affine in
each coordinate. We round deterministically, then delete a vertex whenever
an edge is still present.
-/

namespace OMA.GreenAlt107

open Finset
variable {α : Type} [DecidableEq α]

private def score (S : Finset α) (E : Finset (Finset α)) (q : ℤ) (w : α → ℤ) : ℤ :=
  (∑ x ∈ S, w x) * q ^ 3 - ∑ e ∈ E, ∏ x ∈ e, w x

private def setAt (w : α → ℤ) (a : α) (t : ℤ) (x : α) := if x = a then t else w x

private lemma edge_mix (e : Finset α) (a : α) (q : ℤ) (w : α → ℤ) :
    q * (∏ x ∈ e, w x) =
      w a * (∏ x ∈ e, setAt w a q x) + (q - w a) * (∏ x ∈ e, setAt w a 0 x) := by
  by_cases ha : a ∈ e
  · have splitOff (t : ℤ) :
        (∏ x ∈ e, setAt w a t x) = t * ∏ x ∈ e.erase a, w x := by
      rw [← mul_prod_erase e (setAt w a t) ha, show setAt w a t a = t by simp [setAt]]
      exact congrArg (t * ·) (prod_congr rfl fun x hx => if_neg (mem_erase.mp hx).1)
    rw [splitOff, splitOff, ← mul_prod_erase e w ha]
    ring
  · have same (t : ℤ) : (∏ x ∈ e, setAt w a t x) = ∏ x ∈ e, w x := by
      refine prod_congr rfl fun x hx => ?_
      exact if_neg (show x ≠ a by rintro rfl; exact ha hx)
    rw [same, same]
    ring

private lemma mix (S : Finset α) (E : Finset (Finset α)) (a : α) (q : ℤ) (w : α → ℤ) :
    q * score S E q w =
      w a * score S E q (setAt w a q) + (q - w a) * score S E q (setAt w a 0) := by
  have vs : q * (∑ x ∈ S, w x) =
      w a * (∑ x ∈ S, setAt w a q x) + (q - w a) * (∑ x ∈ S, setAt w a 0 x) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = a
    · subst x
      simp [setAt, mul_comm]
    · simp only [setAt, if_neg hx]
      ring
  have es : q * (∑ e ∈ E, ∏ x ∈ e, w x) =
      w a * (∑ e ∈ E, ∏ x ∈ e, setAt w a q x) +
      (q - w a) * (∑ e ∈ E, ∏ x ∈ e, setAt w a 0 x) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => edge_mix e a q w
  unfold score
  rw [mul_sub, ← mul_assoc, vs, es]
  ring

-- Vertices outside A still have the initial weight p.
private lemma round_set (S : Finset α) (E : Finset (Finset α)) {p q : ℤ}
    (hp : 0 < p) (hpq : p ≤ q) (A : Finset α) :
    ∃ w : α → ℤ, (∀ x ∈ A, w x = 0 ∨ w x = q) ∧ (∀ x ∉ A, w x = p) ∧
      score S E q (fun _ => p) ≤ score S E q w := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => p, by simp, by simp, le_rfl⟩
  | @insert a A ha ih =>
    obtain ⟨w, binary, rest, lower⟩ := ih
    have eq := mix S E a q w
    rw [rest a ha] at eq
    have pick : ∃ t : ℤ, (t = 0 ∨ t = q) ∧ score S E q w ≤ score S E q (setAt w a t) := by
      by_cases high : score S E q w ≤ score S E q (setAt w a q)
      · exact ⟨q, Or.inr rfl, high⟩
      refine ⟨0, Or.inl rfl, ?_⟩
      by_contra! low
      have bad := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (lt_of_not_ge high) hp)
        (mul_le_mul_of_nonneg_left low.le (sub_nonneg.mpr hpq))
      rw [← eq, ← add_mul, show p + (q - p) = q by omega] at bad
      exact lt_irrefl _ bad
    obtain ⟨t, ht, improve⟩ := pick
    refine ⟨setAt w a t, ?_, ?_, lower.trans improve⟩
    · intro x hx
      by_cases h : x = a
      · simpa only [setAt, if_pos h] using ht
      · simpa only [setAt, if_neg h] using binary x ((mem_insert.mp hx).resolve_left h)
    · intro x hx
      simp only [mem_insert, not_or] at hx
      rw [setAt, if_neg hx.1, rest x hx.2]

-- Add the edges one at a time. If all four vertices are still present,
-- their product q^4 pays exactly for the loss of one vertex.
private lemma delete_edges (S : Finset α) (E : Finset (Finset α)) {q : ℤ} (hq : 0 ≤ q)
    (w : α → ℤ) (binary : ∀ x ∈ S, w x = 0 ∨ w x = q)
    (uniform : ∀ e ∈ E, e ⊆ S ∧ e.card = 4) :
    ∃ T ⊆ S, (∀ x ∈ T, w x = q) ∧ (∀ e ∈ E, ¬ e ⊆ T) ∧
      score S E q w ≤ q ^ 4 * T.card := by
  induction E using Finset.induction_on with
  | empty =>
    let U := S.filter (fun x => w x = q)
    have hU : U ⊆ S := filter_subset _ _
    have one : ∀ x ∈ U, w x = q := fun _ h => (mem_filter.mp h).2
    refine ⟨U, hU, one, by simp, ?_⟩
    have sumU : (∑ x ∈ U, w x) = ∑ x ∈ S, w x := by
      refine sum_subset hU fun x hx hn => ?_
      exact (binary x hx).resolve_right fun h => hn (mem_filter.mpr ⟨hx, h⟩)
    unfold score
    rw [sum_empty, sub_zero, ← sumU, sum_eq_card_nsmul one, nsmul_eq_mul]
    exact le_of_eq (by ring)
  | @insert e E he ih =>
    obtain ⟨T, hTS, one, avoid, bound⟩ :=
      ih (fun f hf => uniform f (mem_insert_of_mem hf))
    obtain ⟨sub, four⟩ := uniform e (mem_insert_self _ _)
    have changeScore : score S (insert e E) q w = score S E q w - ∏ x ∈ e, w x := by
      unfold score
      rw [sum_insert he]
      ring
    by_cases live : e ⊆ T
    · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < e.card by omega)
      have paid : (∏ x ∈ e, w x) = q ^ 4 := by
        rw [prod_eq_pow_card (fun x hx => one x (live hx)), four]
      have incl := erase_subset a T
      refine ⟨T.erase a, incl.trans hTS, fun x hx => one x (incl hx), ?_, ?_⟩
      · intro f hf hft
        rcases mem_insert.mp hf with rfl | old
        · exact notMem_erase a T (hft ha)
        · exact avoid f old (hft.trans incl)
      · rw [changeScore, paid]
        have eq : q ^ 4 * (T.card : ℤ) = q ^ 4 * ((T.erase a).card : ℤ) + q ^ 4 := by
          rw [← card_erase_add_one (live ha), Nat.cast_add, Nat.cast_one]
          ring
        omega
    · refine ⟨T, hTS, one, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | old
        · exact live
        · exact avoid f old
      · have cost : 0 ≤ ∏ x ∈ e, w x := by
          refine prod_nonneg fun x hx => ?_
          rcases binary x (sub hx) with h | h <;> rw [h] <;> omega
        rw [changeScore]
        exact (sub_le_self _ cost).trans bound

private theorem alteration : OMA.R_Green31_green_31_variants_sidon_01n_R1_H2_R2.H1 := by
  intro α inst S E p q hp hpq uniform
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hpq' : (p : ℤ) ≤ q := by exact_mod_cast hpq
  obtain ⟨w, binary, _, lower⟩ := round_set S E hp' hpq' S
  obtain ⟨T, sub, _, avoid, upper⟩ :=
    delete_edges S E (hp'.le.trans hpq') w binary uniform
  refine ⟨T, sub, avoid, ?_⟩
  have start : score S E q (fun _ => (p : ℤ)) =
      (p : ℤ) * (q : ℤ)^3 * S.card - (p : ℤ)^4 * E.card := by
    have edges : (∑ e ∈ E, ∏ _x ∈ e, (p : ℤ)) = ∑ _e ∈ E, (p : ℤ)^4 := by
      refine sum_congr rfl fun e he => ?_
      rw [prod_const, (uniform e he).2]
    unfold score
    rw [edges]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h := lower.trans upper
  rw [start] at h
  have z : (p : ℤ) * (q : ℤ)^3 * S.card ≤
      (p : ℤ)^4 * E.card + (q : ℤ)^4 * T.card := by omega
  exact_mod_cast z

end OMA.GreenAlt107

theorem OMA.solution : OMA.R_Green31_green_31_variants_sidon_01n_R1_H2_R2.H1 :=
  OMA.GreenAlt107.alteration
