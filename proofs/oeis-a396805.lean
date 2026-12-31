import OMAStatements.S_oeis_a396805
import Mathlib.Algebra.BigOperators.ModEq

namespace A396805
open OMA.S_oeis_a396805

private def divided (k n : ℕ) : ZMod 5 :=
  (Nat.fast_choose n k : ZMod 5) * (k : ZMod 5) ^ (n - k)

private def iterated (k n : ℕ) : ZMod 5 :=
  let rows : Array ℕ := #[
    1000000000000000000000, 1234012340123401234012,
    1432020410413403002014, 1103034040403102203014,
    1341044310121104121011, 1000000000000000000003]
  ((rows[k]! / 10 ^ (22 - n)) % 10 : ℕ)

private def exponential (n : ℕ) : ZMod 5 := if n = 22 then 4 else 1

private lemma check_all :
    (∀ n : Fin 23, divided 0 n = if n.1 = 0 then 1 else 0) ∧
    (∀ k : Fin 22, divided (k.1 + 1) 0 = 0) ∧
    (∀ k n : Fin 22, divided (k.1 + 1) (n.1 + 1) =
      ∑ j ∈ Finset.range (n.1 + 1), (Nat.fast_choose n.1 j : ZMod 5) * (j + 1) * divided k (n.1 - j)) ∧
    (∀ n : Fin 23, iterated 0 n = if n.1 = 1 then 1 else 0) ∧
    (∀ k : Fin 5, ∀ n : Fin 23, iterated (k.1 + 1) n = ∑ j ∈ Finset.range (n.1 + 1), iterated k j * divided j n) ∧
    (∀ n : Fin 22, exponential (n.1 + 1) =
      ∑ j : Fin (n.1 + 1), (Nat.fast_choose n.1 j.1 : ZMod 5) * iterated 5 (j.1 + 1) * exponential (n.1 - j.1)) := by
  decide +kernel

end A396805

open A396805 OMA.S_oeis_a396805 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396805.main) := fun h => by
  obtain ⟨db, dz, ds, ib, is, es⟩ := check_all
  have res (n : ℕ) : (a n : ZMod 5) = n := by
    cases n with
    | zero => rw [a]; decide
    | succ n => exact (ZMod.intCast_eq_intCast_iff ..).mpr (h _ (by omega))
  let G := fun m => if _ : m < 23 then a m else 0
  have hG : ∀ n < 23, (G n : ZMod 5) = n := fun n hn => by simpa [G, hn] using res n
  have hd (k : ℕ) (hk : k < 23) (n : ℕ) (hn : n < 23) : (egfDivPow G k n : ZMod 5) = divided k n := by
    induction k generalizing n with
    | zero => rw [egfDivPow, db ⟨n, hn⟩]; split <;> simp_all
    | succ k ih =>
      cases n with
      | zero => simpa [egfDivPow] using (dz ⟨k, by omega⟩).symm
      | succ n =>
        rw [egfDivPow, ds ⟨k, by omega⟩ ⟨n, by omega⟩]; push_cast
        exact Finset.sum_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          rw [hG (j + 1) (by omega), ih (by omega) (n - j) (by omega), Nat.choose_eq_fast_choose]; simp
  have hi (k : ℕ) (hk : k ≤ 5) (n : ℕ) (hn : n < 23) : (egfIter G k n : ZMod 5) = iterated k n := by
    induction k generalizing n with
    | zero => rw [egfIter, ib ⟨n, hn⟩]; split <;> simp_all
    | succ k ih =>
      rw [egfIter, egfComp, is ⟨k, by omega⟩ ⟨n, hn⟩]; push_cast
      exact Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj; rw [ih (by omega) j (by omega), hd j (by omega) n hn]
  have he (n : ℕ) (hn : n < 23) : (egfExp (egfIter G 5) n : ZMod 5) = exponential n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [egfExp]; decide
      | succ n =>
        rw [egfExp, es ⟨n, by omega⟩]; push_cast
        exact Finset.sum_congr rfl fun j _ => by
          rw [hi 5 (by omega) (j.1 + 1) (by omega), ih (n - j.1) (by omega) (by omega), Nat.choose_eq_fast_choose]
  have bad := res 23
  rw [a] at bad; push_cast at bad
  change (23 : ZMod 5) * (egfExp (egfIter G 5) 22 : ZMod 5) = 23 at bad
  rw [he 22 (by decide)] at bad
  exact absurd bad (by decide)
