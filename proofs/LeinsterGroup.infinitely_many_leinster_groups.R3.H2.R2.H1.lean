import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2
import Mathlib

namespace OMA.P_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2_H1

lemma cyclic_card (m : ℕ) [NeZero m] : Fintype.card (Multiplicative (ZMod m)) = m := by
  rw [Fintype.card_multiplicative, ZMod.card]

lemma cyclic_leinster (m : ℕ) [NeZero m] (hp : Nat.Perfect m) :
    LeinsterGroup.IsLeinster (Multiplicative (ZMod m)) := by
  classical
  unfold LeinsterGroup.IsLeinster
  rw [cyclic_card]
  have hc : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_eq_fintype_card, cyclic_card]
  have key (H : Subgroup (Multiplicative (ZMod m))) :
      H = (powMonoidHom (α := Multiplicative (ZMod m)) (Nat.card H)).ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      change x ^ Nat.card H = 1
      have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
      first
        | exact congrArg (fun y : H => (y : Multiplicative (ZMod m))) h1
        | exact_mod_cast congrArg (fun y : H => (y : Multiplicative (ZMod m))) h1
        | simpa using congrArg (fun y : H => (y : Multiplicative (ZMod m))) h1
    · rw [IsCyclic.card_powMonoidHom_ker,
        Nat.gcd_eq_right H.card_subgroup_dvd_card]
  calc
    _ = ∑ d ∈ m.divisors, d := by
      apply Finset.sum_bij (fun H _ => Nat.card H.val)
      · intro H _
        apply Nat.mem_divisors.mpr
        exact ⟨H.val.card_subgroup_dvd_card.trans (dvd_of_eq hc), NeZero.ne m⟩
      · intro H _ K _ he
        apply Subtype.ext
        rw [key H.val, key K.val, he]
      · intro d hd
        have hd' := (Nat.mem_divisors.mp hd).1
        refine ⟨⟨(powMonoidHom (α := Multiplicative (ZMod m)) d).ker, inferInstance⟩,
          Finset.mem_univ _, ?_⟩
        exact (IsCyclic.card_powMonoidHom_ker (Multiplicative (ZMod m)) d).trans
          (by rw [hc, Nat.gcd_eq_right hd'])
      · intro H _
        rfl
    _ = 2 * m := by
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul (NeZero.pos m)).mp hp

lemma perfect_big : Nat.Perfect 33550336 := by
  have hpr : Nat.Prime 8191 := by norm_num
  have hcop : Nat.Coprime (2 ^ 12) 8191 := by
    first
      | decide
      | (norm_num; done)
      | exact Nat.Coprime.pow_left 12 ((Nat.coprime_primes Nat.prime_two hpr).mpr (by norm_num))
  have e1 : ∑ d ∈ Nat.divisors (2 ^ 12), d = 8191 := by
    first
      | (rw [Nat.sum_divisors_prime_pow Nat.prime_two] <;>
          (first | decide | norm_num [Finset.sum_range_succ]))
      | (rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] <;>
          (first | decide | norm_num [Finset.sum_range_succ]))
  have e2 : ∑ d ∈ Nat.divisors 8191, d = 8192 := by
    first
      | (rw [Nat.Prime.sum_divisors hpr] <;> norm_num)
      | (rw [Nat.Prime.divisors hpr, Finset.sum_pair (by norm_num)] <;> norm_num)
  have e3 : ∑ d ∈ Nat.divisors (2 ^ 12 * 8191), d = 2 * (2 ^ 12 * 8191) := by
    rw [Nat.Coprime.sum_divisors_mul hcop, e1, e2] <;> norm_num
  have e4 : (33550336 : ℕ) = 2 ^ 12 * 8191 := by norm_num
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num)]
  rw [e4]
  exact e3

end OMA.P_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2_H1

open OMA.P_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2_H1 in
theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2.H1 := by
  unfold OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R2.H1
  intro n hn _ h
  have hp : Nat.Perfect 33550336 := perfect_big
  have hb := h _ _ _ (cyclic_leinster 33550336 hp)
  first
    | rw [cyclic_card] at hb
    | simp only [cyclic_card] at hb
  omega
