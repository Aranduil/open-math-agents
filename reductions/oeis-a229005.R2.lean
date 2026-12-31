import OMAStatements.S_oeis_a229005

-- Reduction oeis-a229005.R2 of A229005: Number of undirected circular permutations i0, i1, ..., in of 0, 1, ..., n such that all the n+1 numbers |i0^2-i1^2|, |i1^2-i2^2|,
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a229005_R2

open Finset

-- Sun, Conjecture 3.13(ii), https://arxiv.org/abs/1309.1679.
-- @wzwzwz9394 reported direct tests through 5000. This finite range
-- includes graphs for which the connectivity criterion fails.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 4 → n ≤ 5000 →
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
      (2 * Int.natAbs (((σ k : ℕ) : ℤ) ^ 2 - ((σ (k + 1) : ℕ) : ℤ) ^ 2) + 1).Prime

-- First conjectural estimate. Bound independent set sizes by nine
-- tenths of the minimum degree, without positing a growth law for it.
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let E := fun x y : Fin (n + 1) =>
      (2 * Int.natAbs (((x : ℕ) : ℤ) ^ 2 - ((y : ℕ) : ℤ) ^ 2) + 1).Prime
    ∀ S : Finset (Fin (n + 1)), (∀ x ∈ S, ∀ y ∈ S, ¬ E x y) →
      ∀ v, 10 * S.card ≤ 9 * (univ.filter (E v)).card

-- Second conjectural estimate. Use common neighbors for two-edge
-- routes (f i = g i) and match exclusive neighborhoods for three-edge
-- routes. Only k hubs need to support these local certificates.
def H3 : Prop :=
  ∀ n : ℕ, 5000 < n →
    let E := fun x y : Fin (n + 1) =>
      (2 * Int.natAbs (((x : ℕ) : ℤ) ^ 2 - ((y : ℕ) : ℤ) ^ 2) + 1).Prime
    ∀ k : ℕ, (∀ v, 10 * k ≤ 9 * (univ.filter (E v)).card) →
      ∃ B : Finset (Fin (n + 1)), k ≤ B.card ∧ ∀ h ∈ B, ∀ x, h ≠ x → ¬ E h x →
        ∃ f g : Fin k → Fin (n + 1),
          (∀ i, E h (f i) ∧ (f i = g i ∨ E (f i) (g i)) ∧ E (g i) x) ∧
          Pairwise (fun i j => Disjoint ({f i, g i} : Finset _) {f j, g j})

-- Chvátal and Erdős, Discrete Math. 2 (1972), Theorem 1.
-- https://www.renyi.hu/~p_erdos/1972-02.pdf
-- Connectivity at least the independence number suffices. After
-- deleting fewer than |S| vertices, any two-coloring constant along
-- surviving edges must be constant on all remaining vertices.
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ E : Fin (n + 1) → Fin (n + 1) → Prop,
    (∀ x, ¬ E x x) → (∀ x y, E x y → E y x) →
    (∀ S D : Finset (Fin (n + 1)), (∀ x ∈ S, ∀ y ∈ S, ¬ E x y) →
      D.card < S.card → ∀ c : Fin (n + 1) → Bool,
      (∀ x ∉ D, ∀ y ∉ D, E x y → c x = c y) →
      ∀ x ∉ D, ∀ y ∉ D, c x = c y) →
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, E (σ i) (σ (i + 1))

-- If all routes were blocked, choosing one deleted vertex per route
-- would inject the index set into the deleted set.
lemma surviving_route {V : Type} [DecidableEq V] {k : ℕ} (D : Finset V)
    (small : D.card < k) (f g : Fin k → V)
    (sep : Pairwise (fun i j => Disjoint ({f i, g i} : Finset V) {f j, g j})) :
    ∃ i, f i ∉ D ∧ g i ∉ D := by
  by_contra blocked
  let p (i : Fin k) := if f i ∈ D then f i else g i
  have deleted (i : Fin k) : p i ∈ D := by
    unfold p
    split
    · assumption
    · rename_i hf
      by_contra hg
      exact blocked ⟨i, hf, hg⟩
  have used (i : Fin k) : p i ∈ ({f i, g i} : Finset V) := by
    unfold p
    split <;> simp
  have inj : Function.Injective p := by
    intro i j h
    by_contra ne
    have hj : p i ∈ ({f j, g j} : Finset V) := by rw [h]; exact used j
    exact disjoint_left.mp (sep ne) (used i) hj
  have le : (univ : Finset (Fin k)).card ≤ D.card :=
    card_le_card_of_injOn p (fun i _ => deleted i) inj.injOn
  exact small.not_ge (by simpa using le)

-- A surviving hub ties every surviving vertex to the same side of
-- the proposed cut. This argument works for arbitrary edge relations.
lemma no_cut {V : Type} [DecidableEq V] (E : V → V → Prop) {k : ℕ}
    (B D : Finset V) (many : k ≤ B.card) (small : D.card < k)
    (routes : ∀ h ∈ B, ∀ x, h ≠ x → ¬ E h x →
      ∃ f g : Fin k → V, (∀ i, E h (f i) ∧ (f i = g i ∨ E (f i) (g i)) ∧ E (g i) x) ∧
        Pairwise (fun i j => Disjoint ({f i, g i} : Finset V) {f j, g j}))
    (c : V → Bool) (edge : ∀ x ∉ D, ∀ y ∉ D, E x y → c x = c y) :
    ∀ x ∉ D, ∀ y ∉ D, c x = c y := by
  obtain ⟨h, hb, hd⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le many)
  have same (x : V) (hx : x ∉ D) : c h = c x := by
    by_cases eq : h = x
    · exact congrArg c eq
    by_cases adj : E h x
    · exact edge h hd x hx adj
    obtain ⟨f, g, path, sep⟩ := routes h hb x eq adj
    obtain ⟨i, hf, hg⟩ := surviving_route D small f g sep
    obtain ⟨first, mid, last⟩ := path i
    have middle : c (f i) = c (g i) :=
      mid.elim (congrArg c) (edge _ hf _ hg)
    exact (edge _ hd _ hf first).trans (middle.trans (edge _ hg _ hx last))
  intro x hx y hy
  exact (same x hx).symm.trans (same y hy)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229005.main := by
  intro small bound hubs ce n hn n2 n4
  rcases le_or_gt n 5000 with finite | large
  · exact small n hn n2 n4 finite
  let E := fun x y : Fin (n + 1) =>
    (2 * Int.natAbs (((x : ℕ) : ℤ) ^ 2 - ((y : ℕ) : ℤ) ^ 2) + 1).Prime
  apply ce n (by omega) E
  · intro x
    simp [E, Nat.not_prime_one]
  · intro x y h
    unfold E at *
    rwa [← neg_sub, Int.natAbs_neg]
  intro S D independent few c edge
  obtain ⟨B, many, routes⟩ := hubs n large S.card (bound n large S independent)
  exact no_cut E B D many few routes c edge

end OMA.R_oeis_a229005_R2
