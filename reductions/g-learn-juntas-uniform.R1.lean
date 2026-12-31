import OMAStatements.S_g_learn_juntas_uniform
import Mathlib

-- Reduction g-learn-juntas-uniform.R1
-- Credit: @iKzN with OpenAI Codex
-- Universal sets for juntas: Bshouty, https://proceedings.mlr.press/v98/bshouty19a.html
-- Sample a covering array and interpolate a labelled table on a small separating key.

namespace OMA.R_g_learn_juntas_uniform_R1

open OMA.S_g_learn_juntas_uniform Finset
open scoped Classical

/-- At least two thirds of the ordered samples cover every pattern on at most 2k columns. -/
def H1 : Prop :=
  ∀ n k m : ℕ, (2 * n + 2) * 2 ^ (2 * k) ≤ m →
    2 * 2 ^ (m * n) ≤ 3 * Nat.card {xs : Fin m → Fin n → Bool //
      ∀ U : Finset (Fin n), U.card ≤ 2 * k → ∀ x : Fin n → Bool,
        ∃ i, ∀ j ∈ U, xs i j = x j}

/-- Deterministic interpolation on covering arrays. Some k or fewer columns separate
oppositely labelled rows. Emit a valid circuit looking up the labels on any such key.
The input includes neither a key nor a description of a target function. -/
def H2 : Prop :=
  ∃ L : List Bool → List Bool, PolyTimeFun L ∧
    ∀ (n k q m : ℕ) (xs : Fin m → Fin n → Bool) (ys : Fin m → Bool), 1 ≤ q →
      (∀ U : Finset (Fin n), U.card ≤ 2 * k → ∀ x : Fin n → Bool,
        ∃ i, ∀ j ∈ U, xs i j = x j) →
      (∃ S : Finset (Fin n), S.card ≤ k ∧
        ∀ i j, (∀ a ∈ S, xs i a = xs j a) → ys i = ys j) →
      ∃ (C : Circuit) (T : Finset (Fin n)),
        L (unary n ++ unary (2 ^ k) ++ unary q ++
          (List.ofFn fun i => (List.ofFn (xs i) ++ [ys i]).flatMap digit ++ endGroup).flatten)
            = encodeCircuit C ∧
        C.Valid n ∧ T.card ≤ k ∧
        ∀ (x : Fin n → Bool) i, (∀ a ∈ T, x a = xs i a) → C.eval (List.ofFn x) = ys i

theorem main : H1 → H2 → type_of% @OMA.S_g_learn_juntas_uniform.main := by
  rintro cov ⟨L, hL, fit⟩
  let p : Polynomial ℕ := (2 * Polynomial.X + 2) * Polynomial.X ^ 2
  refine ⟨L, p, 0, hL, ?_⟩
  intro n k q f hq hf
  obtain ⟨S, hS, hf⟩ := hf
  let m := p.eval (n + 2 ^ k + q)
  have hm : (2 * n + 2) * 2 ^ (2 * k) ≤ m := by
    have hn : n ≤ n + 2 ^ k + q := (Nat.le_add_right n _).trans (Nat.le_add_right _ _)
    have hp : 2 ^ k ≤ n + 2 ^ k + q := (Nat.le_add_left _ n).trans (Nat.le_add_right _ _)
    simp [m, p]
    rw [show 2 * k = k * 2 by omega, pow_mul]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 2)
      (Nat.pow_le_pow_left hp 2)
  let D := {xs : Fin m → Fin n → Bool //
    ∀ U : Finset (Fin n), U.card ≤ 2 * k → ∀ x : Fin n → Bool,
      ∃ i, ∀ j ∈ U, xs i j = x j}
  let Y := {w : (Fin m → Fin n → Bool) × (Fin 0 → Bool) //
    Good q f (L (learnerInput k q f w.1 w.2))}
  have ok (d : D) : Good q f (L (learnerInput k q f d.val (fun _ : Fin 0 => false))) := by
    obtain ⟨C, T, out, hv, ht, lookup⟩ :=
      fit n k q m d.val (fun i => f (d.val i)) hq d.property
        ⟨S, hS, fun i j h => hf _ _ h⟩
    refine ⟨C, by simpa [learnerInput] using out, hv, ?_⟩
    -- Although the two keys may differ, each query has a row matching both.
    have exactness (x : Fin n → Bool) : C.eval (List.ofFn x) = f x := by
      obtain ⟨i, hi⟩ := d.property (S ∪ T) ((card_union_le _ _).trans (by omega)) x
      exact (lookup x i (fun a ha => (hi a (mem_union_right _ ha)).symm)).trans
        (hf _ _ fun a ha => hi a (mem_union_left _ ha))
    simp [exactness]
  let lift : D → Y := fun d => ⟨(d.val, fun _ => false), ok d⟩
  have inj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (congrArg (fun y : Y => y.val.1) h)
  have hcard : Nat.card D ≤ Nat.card Y := Nat.card_le_card_of_injective lift inj
  have ans := (cov n k m hm).trans (Nat.mul_le_mul_left 3 hcard)
  generalize he : Polynomial.eval (n + 2 ^ k + q) (0 : Polynomial ℕ) = c
  rw [Polynomial.eval_zero] at he
  subst c
  exact ans

end OMA.R_g_learn_juntas_uniform_R1
