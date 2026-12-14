import OMAStatements.S_erdos_919

namespace OMA.R_erdos_919_R1

open OMA.S_erdos_919

/-- A ladder system with a gap between the global and local covering numbers.
A piece is sparse when each member sees only finitely many earlier members
on its ladder. Pieces in a cover may overlap. -/
def H1 : Prop :=
  ∃ L : V → Set V,
    (∀ C : Set.Iio (Cardinal.aleph.{0} 1).ord → Set V, (∀ x, ∃ i, x ∈ C i) →
      ∃ i, ∃ y ∈ C i, {x | x ∈ C i ∧ x < y ∧ x ∈ L y}.Infinite) ∧
    ∀ S : Set V, Ordinal.type ((· < ·) : S → S → Prop) < Ordinal.lift.{1} omega2sq →
      ∃ T : ℕ → Set V, (∀ x ∈ S, ∃ n, x ∈ T n) ∧
        ∀ n, ∀ y ∈ T n, {x | x ∈ T n ∧ x < y ∧ x ∈ L y}.Finite

/-- Greedy labeling in the ordinal order, with finitely many forbidden
predecessors at each stage. Values off the piece are unrestricted. -/
def H2 : Prop :=
  ∀ (L : V → Set V) (T : Set V),
    (∀ y ∈ T, {x | x ∈ T ∧ x < y ∧ x ∈ L y}.Finite) →
    ∃ f : V → ℕ, ∀ x ∈ T, ∀ y ∈ T, x < y → x ∈ L y → f x ≠ f y

theorem main : H1 → H2 → type_of% @OMA.S_erdos_919.main := by
  classical
  rintro ⟨L, large, small⟩ greedy
  let G := SimpleGraph.fromRel (fun x y : V => x < y ∧ x ∈ L y)
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨c⟩
    obtain ⟨i, y, hy, hmany⟩ := large (fun i => {x | c x = i}) (fun x => ⟨c x, rfl⟩)
    obtain ⟨x, hx, hxy, hL⟩ := hmany.nonempty
    exact c.valid (show G.Adj x y from ⟨hxy.ne, Or.inl ⟨hxy, hL⟩⟩)
      ((show c x = i from hx).trans (show c y = i from hy).symm)
  · intro S hS
    obtain ⟨T, cover, sparse⟩ := small S hS
    choose k hk using fun x : S => cover x x.property
    choose f hf using fun n => greedy L (T n) (sparse n)
    let col := fun x : S => Nat.pair (k x) (f (k x) x)
    have sep (x y : S) (h : x.val < y.val ∧ x.val ∈ L y.val) : col x ≠ col y := by
      intro he
      obtain ⟨hidx, hval⟩ := Nat.pair_eq_pair.mp he
      rw [← hidx] at hval
      exact hf (k x) x (hk x) y (hidx.symm ▸ hk y) h.1 h.2 hval
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y h
    change G.Adj x.val y.val at h
    exact h.2.elim (sep x y) (fun e => (sep y x e).symm)

end OMA.R_erdos_919_R1
