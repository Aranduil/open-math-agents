import OMAReductions.R_oeis_a216835_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A216835 (Vladimir Shevelev)
-- The orbit with seeds 5 and 7 also occurs inside a different conditional proof by @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8f7c32d091462553a280dfd54262061dfee92f7/reductions/oeis-a216835.R1.lean#L103-L126

open OMA.S_oeis_a216835

namespace GoldbachOrbit

/-- Primes above two keep the argument of the recursion even and at least six. -/
abbrev Seed := {p : ℕ // p.Prime ∧ 3 ≤ p}

/-- Each sum already has a partition given by the two input primes.
Its maximal summand is at least the more recent input. -/
lemma next_exists (x y : Seed) :
    ∃ z : Seed, IsLargestGoldbachSummand (x.val + y.val) z.val := by
  classical
  let s := x.val + y.val
  let F := (Finset.range s).filter fun p => p.Prime ∧ (s - p).Prime
  have candidate : y.val ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_add_of_pos_left x.property.1.pos),
      y.property.1,by simpa [s] using x.property.1⟩
  let h : F.Nonempty := ⟨_,candidate⟩
  have top := Finset.mem_filter.mp (F.max'_mem h)
  refine ⟨⟨F.max' h,top.2.1,y.property.2.trans (F.le_max' _ candidate)⟩,
    ⟨Finset.mem_range.mp top.1,top.2⟩,?_⟩
  intro p hp
  exact F.le_max' p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1,hp.2⟩)

theorem orbit (x y : Seed) :
    ∃ a : ℕ → ℕ, a 0 = x.val ∧ a 1 = y.val ∧
      ∀ n : ℕ, IsLargestGoldbachSummand (a n + a (n+1)) (a (n+2)) := by
  let pairs : ℕ → Seed × Seed :=
    Nat.rec (x,y) (fun _ p => (p.2,(next_exists p.1 p.2).choose))
  exact ⟨fun n => (pairs n).1.val, rfl, rfl,
    fun n => (next_exists (pairs n).1 (pairs n).2).choose_spec⟩

end GoldbachOrbit

theorem OMA.solution : OMA.R_oeis_a216835_R1.H1 :=
  GoldbachOrbit.orbit ⟨5, by decide, by decide⟩ ⟨7, by decide, by decide⟩
