import OMAStatements.S_oeis_a396805
import Mathlib.Algebra.BigOperators.ModEq

/-! Volkopat's disproof in #23582 identifies degree 23. Under the conjecture the
truncated input has coefficients 0,1,…,22 modulo 5. For the resulting series g(x) = x exp(x), the normalized
coefficients of its k-th divided power are choose(n,k) k^(n-k). We check this
formula, five iterations of composition, and their exponential through degree 22
using the defining recurrences in the prime field. -/
open OMA.S_oeis_a396805

private def divided (k n : ℕ) : ZMod 5 :=
  (Nat.fast_choose n k : ZMod 5) * (k : ZMod 5) ^ (n - k)

/-- Each row lists the coefficients of a compositional iterate from degree
zero to degree 22. The five stored rows have a leading zero, omitted in decimal. -/
private def iterated : ℕ → ℕ → ZMod 5
  | 0,n => if n = 1 then 1 else 0
  | k+1,n =>
    let rows : Array ℕ := #[
      1234012340123401234012,1432020410413403002014,
      1103034040403102203014,1341044310121104121011,1000000000000000000003]
    ((rows[k]! / 10 ^ (22-n)) % 10 : ℕ)

private def exponential (n : ℕ) : ZMod 5 := if n = 22 then 4 else 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396805.main) := by
  intro h
  have residue (n : ℕ) : (a n : ZMod 5) = (n : ZMod 5) := by
    cases n with
    | zero => rw [a]; decide
    | succ n => exact (ZMod.intCast_eq_intCast_iff ..).mpr (h _ (by omega))
  let G (i : ℕ) := if _ : i < 23 then a i else 0
  have hG (i) (hi : i < 23) : (G i : ZMod 5) = i := by simpa [G,hi] using residue i
  have D : ∀ k n : Fin 22, divided (k.val + 1) (n.val + 1) =
      ∑ j ∈ Finset.range (n.val + 1), (Nat.fast_choose n.val j : ZMod 5) * (j + 1) * divided k (n.val - j) := by
    decide +kernel
  have I : ∀ k : Fin 5, ∀ n : Fin 23,
      iterated (k.val + 1) n = ∑ j ∈ Finset.range (n.val + 1), iterated k j * divided j n := by
    decide +kernel
  have E : ∀ n : Fin 22, exponential (n.val + 1) =
      ∑ j : Fin (n.val + 1), (Nat.fast_choose n.val j.val : ZMod 5) *
        iterated 5 (j.val + 1) * exponential (n.val - j.val) := by decide +kernel
  have hd (k n : ℕ) (hk : k < 23) (hn : n < 23) :
      (egfDivPow G k n : ZMod 5) = divided k n := by
    induction k generalizing n with
    | zero => cases n <;> simp [egfDivPow,divided,← Nat.choose_eq_fast_choose]
    | succ k ih =>
      cases n with
      | zero => simp [egfDivPow,divided,← Nat.choose_eq_fast_choose]
      | succ n =>
        rw [egfDivPow,D ⟨k,by omega⟩ ⟨n,by omega⟩]
        push_cast
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        simp (disch := omega) only [hG,ih,Nat.choose_eq_fast_choose,Nat.cast_add,Nat.cast_one]
  have hi (k n : ℕ) (hk : k ≤ 5) (hn : n < 23) :
      (egfIter G k n : ZMod 5) = iterated k n := by
    induction k generalizing n with
    | zero => simp [egfIter,iterated]
    | succ k ih =>
      rw [egfIter,egfComp,I ⟨k,by omega⟩ ⟨n,hn⟩]
      push_cast
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp (disch := omega) only [ih,hd]
  have he (n : ℕ) (hn : n < 23) :
      (egfExp (egfIter G 5) n : ZMod 5) = exponential n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [egfExp]; decide
      | succ n =>
        rw [egfExp,E ⟨n,by omega⟩]
        push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp (disch := omega) only [hi,ih,Nat.choose_eq_fast_choose]
  have bad := residue 23
  rw [a] at bad
  push_cast at bad
  change (23 : ZMod 5) * (egfExp (egfIter G 5) 22 : ZMod 5) = 23 at bad
  rw [he 22 (by decide)] at bad
  exact absurd bad (by decide)
