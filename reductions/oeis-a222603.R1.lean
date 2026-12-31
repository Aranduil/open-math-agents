import OMAStatements.S_oeis_a222603

-- Reduction oeis-a222603.R1 of A222603: a(1)=1; for n>0, a(n+1) is the least practical number q>a(n) such that 2(a(n)+1)-q is practical.
-- Credit: @perturbedmuffin
-- The funnel idea (a practical P that every h-chain from below must pass through) follows
-- @Goldgom's singleton-cut remark in desk note #985821.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a222603_R1

open OMA.S_oeis_a222603

/-- Funnels exist beyond every bound: arbitrarily large practical `P` with `h p ≤ P` for every
practical `p < P`. Numerically there are 189 funnels below `10^6` (1, 2, 4, 6, 8, 12, 18, 20,
24, 30, 32, ...), and consecutive funnels there differ by a factor of at most `7/3`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧ IsPractical P ∧ ∀ p : ℕ, IsPractical p → p < P → h p ≤ P

/-- `h` is well defined on practical numbers: `h p` is practical and larger than `p`. The
candidate set contains `2 * p`, because `2 * p` and `2` are practical and `2 * p + 2 = 2 * (p + 1)`. -/
def H2 : Prop :=
  ∀ p : ℕ, IsPractical p → IsPractical (h p) ∧ p < h p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222603.main := by
  intro h1 h2 p q hp hq
  obtain ⟨P, hNP, -, hfun⟩ := h1 (max p q)
  -- every practical `x ≤ P` reaches `P` along the chain `x, h x, h (h x), ...`
  have key : ∀ k x : ℕ, P - x = k → IsPractical x → x ≤ P → H.Reachable x P := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx hxP
      rcases eq_or_lt_of_le hxP with rfl | hlt
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨hhx, hxh⟩ := h2 x hx
        have hhP : h x ≤ P := hfun x hx hlt
        have hadj : H.Adj x (h x) :=
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxh.ne, Or.inl ⟨hx, hhx, hxh, rfl⟩⟩
        exact hadj.reachable.trans (ih (P - h x) (by omega) (h x) rfl hhx hhP)
  have rp := key _ p rfl hp (le_trans (le_max_left _ _) hNP)
  have rq := key _ q rfl hq (le_trans (le_max_right _ _) hNP)
  exact rp.trans rq.symm

end OMA.R_oeis_a222603_R1
