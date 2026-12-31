import OMAStatements.S_b2_tcs_6728
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Clique precoloring and inclusion-exclusion for independent covers.
-- Background: Cygan et al., Parameterized Algorithms, Section 10.1.3.

namespace OMA.R_b2_tcs_6728_R1

open OMA.S_b2_tcs_6728 Finset
open scoped Classical

-- The signed sum counts covers of U by a choice from each labelled family.
def H1 : Prop :=
  ∀ (n q : ℕ) (U : Finset (Fin n)) (F : Fin q → Finset (Finset (Fin n))),
    0 < (∑ D ∈ U.powerset, (-1 : ℤ) ^ D.card *
        ∏ i : Fin q, ∑ Y : ↥(F i), if Disjoint D Y.val then (1 : ℤ) else 0) ↔
      ∃ g : ∀ i, ↥(F i), ∀ v ∈ U, ∃ i, v ∈ (g i).val

-- Prescribe distinct colors on a clique C. Only vertices outside C need
-- inclusion-exclusion. Each factor counts independent extensions of a
-- single color avoiding D. The remaining task includes all resource bounds.
-- It suffices to certify the returned q and exclude only its predecessor,
-- using just one injection at each feasible palette size.
def H2 : Prop :=
  ∃ (M : Machine) (K c d : ℕ), rejectsMalformed M ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ C : Finset (Fin n), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
        (∀ v ∉ C, ∃ u ∈ C, ¬ G.Adj u v) ∧
        let U := univ \ C
        let score := fun (q : ℕ) (e : ↥C ↪ Fin q) =>
          let F := fun i : Fin q => univ.filter fun Y : Finset (Fin n) =>
            (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧ (∀ x : ↥C, x.val ∈ Y ↔ e x = i)
          (∑ D ∈ U.powerset, (-1 : ℤ) ^ D.card *
              ∏ i : Fin q, ∑ Y : ↥(F i), if Disjoint D Y.val then (1 : ℤ) else 0)
        ∃ t q : ℕ, t ≤ (K + 1) * 2 ^ n * (n + 1) ^ c ∧
          (run M (triangleBits G) t).halted = some true ∧
          (run M (triangleBits G) t).output = bin q ∧
          (run M (triangleBits G) t).visited.card ≤ (K + 1) * (n + 1) ^ d ∧
          (∃ e, 0 < score q e) ∧
          (q = 0 ∨ (Nonempty (↥C ↪ Fin (q - 1)) → ∃ e, score (q - 1) e ≤ 0))

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_6728.main := by
  rintro h ⟨M, K, c, d, bad, good⟩
  refine ⟨M, K, c, d, bad, ?_⟩
  intro n G
  obtain ⟨C, hC, _, rest⟩ := good n G
  let U := univ \ C
  let F := fun (q : ℕ) (e : ↥C ↪ Fin q) (i : Fin q) =>
    univ.filter fun Y : Finset (Fin n) =>
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) ∧ (∀ x : ↥C, x.val ∈ Y ↔ e x = i)
  let score := fun (q : ℕ) (e : ↥C ↪ Fin q) =>
    (∑ D ∈ U.powerset, (-1 : ℤ) ^ D.card *
        ∏ i : Fin q, ∑ Y : ↥(F q e i), if Disjoint D Y.val then (1 : ℤ) else 0)
  have injC (q : ℕ) (col : G.Coloring (Fin q)) :
      Function.Injective (fun x : ↥C => col x.val) := by
    intro x y heq
    apply Subtype.ext
    exact Classical.byContradiction fun hne => col.valid (hC _ x.property _ y.property hne) heq
  have test_iff (q : ℕ) (e : ↥C ↪ Fin q) : 0 < score q e ↔ G.Colorable q := by
    constructor
    · intro test
      obtain ⟨g, cover⟩ := (h n q U (F q e)).mp test
      have allV (v : Fin n) : ∃ i, v ∈ (g i).val := by
        by_cases hv : v ∈ C
        · let x : ↥C := ⟨v, hv⟩
          exact ⟨e x, ((mem_filter.mp (g (e x)).property).2.2 x).mpr rfl⟩
        · exact cover v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
      choose color hc using allV
      refine ⟨SimpleGraph.Coloring.mk color ?_⟩
      intro u v huv eq
      exact (mem_filter.mp (g (color v)).property).2.1 u (eq ▸ hc u) v (hc v) huv
    · rintro ⟨col⟩
      have inj := injC q col
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ e inj e.injective
      let Y := fun i : Fin q => univ.filter fun v => σ (col v) = i
      have hY (i : Fin q) : Y i ∈ F q e i := by
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro u hu v hv adj
          exact col.valid adj (σ.injective
            ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
        · intro x
          simp [Y, hσ x]
      apply (h n q U (F q e)).mpr
      exact ⟨fun i => ⟨Y i, hY i⟩, fun v _ =>
        ⟨σ (col v), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
  obtain ⟨t, q, ht, halt, out, space, ⟨e, hy⟩, hn⟩ := rest
  refine ⟨t, ht, halt, out.trans (congrArg bin ?_), space⟩
  have yes : G.Colorable q := (test_iff q e).mp hy
  have least : IsLeast {r : ℕ | G.Colorable r} q := by
    refine ⟨yes, ?_⟩
    intro r hr
    by_contra! hlt
    have low : G.Colorable (q - 1) :=
      SimpleGraph.Colorable.mono (show r ≤ q - 1 by omega) hr
    rcases hn with hz | hn
    · omega
    obtain ⟨col⟩ := low
    obtain ⟨e', he'⟩ := hn ⟨⟨_, injC _ col⟩⟩
    exact (not_lt.mpr he') ((test_iff _ e').mpr ⟨col⟩)
  exact least.csInf_eq.symm

end OMA.R_b2_tcs_6728_R1
