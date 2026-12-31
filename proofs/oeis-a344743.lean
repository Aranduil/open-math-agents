import OMAStatements.S_oeis_a344743
import Mathlib

open OMA.S_oeis_a344743

private def bump : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

private lemma bounds : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → Even l.length →
    revAltSum l ≤ 0 ∧ (l ≠ [] → revAltSum (bump l) < 0)
  | [], _, _ => by simp [revAltSum]
  | [_], _, he => by simp at he
  | a :: b :: t, hd, he => by
    have rc (x y : ℕ) (s : List ℕ) : revAltSum (x :: y :: s) = (-1 : ℤ) ^ s.length * ((y : ℤ) - x) + revAltSum s := by
      unfold revAltSum
      show ∑ i : Fin (s.length + 1 + 1), (-1 : ℤ) ^ (s.length + 1 + 1 - 1 - (i : ℕ)) * ((x :: y :: s).get i : ℤ) = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        show ∀ i : Fin s.length, s.length + 1 + 1 - 1 - (i.val + 1 + 1) = s.length - 1 - i.val from fun _ => by omega]
      rw [show s.length + 1 + 1 - 1 - 0 = s.length + 1 by omega, show s.length + 1 + 1 - 1 - (0 + 1) = s.length by omega, pow_succ]; ring
    simp only [List.pairwise_cons] at hd
    have hab := hd.1 b (by simp)
    have ht : Even t.length := by obtain ⟨r, hr⟩ := he; simp only [List.length_cons] at hr; exact ⟨r - 1, by omega⟩
    have ih := (bounds t hd.2.2 ht).1
    simp only [bump, rc, ht.neg_one_pow, one_mul, Nat.cast_add, Nat.cast_one]
    constructor <;> intros <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a344743.main := by
  intro k
  have bdesc : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → (bump l).Pairwise (· ≥ ·)
    | [], _ => by simp [bump]
    | a :: t, hd => by rw [bump, List.pairwise_cons] at *; exact ⟨fun x hx => by have := hd.1 x hx; omega, hd.2⟩
  have bpos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ x ∈ bump l, 0 < x
    | [], _ => by simp [bump]
    | _ :: t, hp => by simpa [bump] using fun x hx => hp x (by simp [hx])
  have bsum : ∀ l : List ℕ, l ≠ [] → (bump l).sum = l.sum + 1
    | [], h => absurd rfl h
    | _ :: _, _ => by simp [bump]; omega
  have binj : Function.Injective bump := fun l m => by cases l <;> cases m <;> simp [bump]
  have ssum (p : Nat.Partition (2 * k + 1)) : (p.parts.sort (· ≥ ·)).sum = 2 * k + 1 := by
    simpa only [Multiset.sum_coe] using (congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))).trans p.parts_sum
  have sne (p : Nat.Partition (2 * k + 1)) : p.parts.sort (· ≥ ·) ≠ [] := fun h => by simpa [h] using ssum p
  have srtd (p : Nat.Partition (2 * k + 1)) : ((bump (p.parts.sort (· ≥ ·)) : Multiset ℕ).sort (· ≥ ·)) = bump (p.parts.sort (· ≥ ·)) := by
    rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ (by simpa using bdesc _ (Multiset.pairwise_sort p.parts (· ≥ ·)))
  let F : {p : Nat.Partition (2 * k + 1) // Odd (p.parts.filter (· % 2 = 1)).card ∧ Odd (p.parts.filter (· % 2 = 0)).card} →
      {p : Nat.Partition (2 * (k + 1)) // revAltSum (p.parts.sort (· ≥ ·)) < 0} := fun x =>
    ⟨⟨(bump (x.1.parts.sort (· ≥ ·)) : Multiset ℕ),
      fun {i} hi => bpos _ (fun _ hy => x.1.parts_pos ((Multiset.mem_sort _).mp hy)) i hi,
      by rw [Multiset.sum_coe, bsum _ (sne x.1), ssum]; ring⟩, by
      change revAltSum ((bump (x.1.parts.sort (· ≥ ·)) : Multiset ℕ).sort _) < 0
      rw [srtd]; apply (bounds _ (Multiset.pairwise_sort _ _) ?_).2 (sne x.1)
      have e := congrArg Multiset.card (Multiset.filter_add_not (· % 2 = 1) x.1.parts)
      rw [Multiset.card_add, Multiset.filter_congr (p := fun a => ¬ a % 2 = 1) (q := fun a => a % 2 = 0) (fun _ _ => by omega)] at e
      simpa [← e] using x.2.1.add_odd x.2.2⟩
  refine Nat.card_le_card_of_injective F fun x y h => ?_
  have e := congrArg (fun z => z.1.parts.sort (· ≥ ·)) h
  change (bump (x.1.parts.sort (· ≥ ·)) : Multiset ℕ).sort _ = (bump (y.1.parts.sort (· ≥ ·)) : Multiset ℕ).sort _ at e
  rw [srtd, srtd] at e
  exact Subtype.ext <| Nat.Partition.ext <| by simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) (binj e)
