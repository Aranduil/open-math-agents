import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1

-- Step Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos560.erdos_560.variants.conlon_fox_wigderson.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons

/-!
Finite Ramsey existence for the complete bipartite graph `K_{n,n}` in two colours: a known
result, formalized. It is the existence half behind the upper bound of Erdős, Faudree, Rousseau
and Schelp (1978) and of Nešetřil and Rödl (1978); no bound on the size of the host is claimed.

The host is `K_{2n+1,b}` with `b` larger than `n` times the number of pairs
(colour, injection of `Fin n` into the `2n+1` left vertices).
* Majority: a right vertex `v` sees the `2n+1` left vertices in two colours, so one colour class
  has at least `n` elements; this gives a pair `p v` = (colour, injection) that is monochromatic
  at `v`.
* Pigeonhole: more than `n` right vertices share one pair `(c, g)`.
* The image of `g` and `n` of those right vertices span a copy of `K_{n,n}` all of whose edges
  have colour `c`: it lies in `R` if `c` holds and in `F \ R` otherwise.
The case `n = 0` is covered by the same argument.

Reused from the accepted proof of Erdos560.erdos_560.variants.upper_bound in this repository
(proofs/Erdos560.erdos_560.variants.upper_bound.lean, current version committed by Vigants as
84b529102fd9, after earlier versions by Yusuke Hayashi, futurum-dev and Michael Bisbjerg): the
complete bipartite host moved to `Fin` by `overFinIso`, colours as `Prop`, and the shape of the
final copy `e ∘ Sum.map g t`. Different here: one pigeonhole argument replaces the Jensen count,
and the pigeonhole runs over the right vertices themselves.
-/

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n
  have mono {α : Type} [Fintype α] {k : ℕ} (p : Fin k → α) (h : Fintype.card α * n < k) :
      ∃ c, ∃ t : Fin n ↪ Fin k, ∀ i, p (t i) = c := by
    obtain ⟨c, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := n) p (by simpa using h)
    obtain ⟨t, ht⟩ := Function.Embedding.exists_of_card_le_finset
      ((Fintype.card_fin n).trans_le hy.le)
    exact ⟨c, t, λ i ↦ (Finset.mem_filter.1 (ht ⟨i, rfl⟩)).2⟩
  let L := Fin (2 * n + 1)
  let A := Prop × (Fin n ↪ L)
  let b := Fintype.card A * n + 1
  let F := completeBipartiteGraph L (Fin b)
  let e := F.overFinIso rfl
  refine ⟨_, F.overFin rfl, λ R _ ↦ ?_⟩
  -- majority: every right vertex has a monochromatic injection of `Fin n` into the left side
  have key : ∀ v : Fin b, ∃ p : A,
      ∀ i, R.Adj (e (.inl (p.2 i))) (e (.inr v)) ↔ p.1 := by
    intro v
    obtain ⟨c, g, h⟩ := mono (λ u ↦ R.Adj (e (.inl u)) (e (.inr v))) (by simp)
    exact ⟨(c, g), λ i ↦ iff_of_eq (h i)⟩
  choose p hp using key
  obtain ⟨⟨c, g⟩, t, ht⟩ := mono p (Nat.lt_succ_self _)
  have hk : ∀ i j, R.Adj (e (.inl (g i))) (e (.inr (t j))) ↔ c := by
    intro i j
    simpa only [ht j] using hp (t j) i
  -- the copy of `K_{n,n}`, in `R` when `c` holds and in `F \ R` otherwise
  by_cases hc : c <;> [left; right] <;>
    refine ⟨⟨⟨e ∘ Sum.map g t, ?_⟩, e.injective.comp (g.injective.sumMap t.injective)⟩⟩ <;>
    rintro (i | i) (j | j) <;>
    simp [hk, hc, F, e.map_adj_iff, R.adj_comm (e (.inr _)) (e (.inl _))]
