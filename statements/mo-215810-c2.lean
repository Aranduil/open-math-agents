-- corrects: mo-215810
import Mathlib

/-!
# Interlacing step for signed adjacency matrices (Marcus–Spielman–Srivastava)

Source: https://mathoverflow.net/questions/215810
Credit: @xor2k, @yhay81

The question. Referring to Marcus, Spielman and Srivastava, *Interlacing families I* (Annals of
Mathematics 182 (2015), arXiv:1304.4132), the question asks why the inequality
`max-root(∑_s det(xI - A_s)) ≤ max-root(𝔼_s det(xI - A_s))` holds for the symmetric `±1` signed
adjacency matrices `A_s` of a graph `G`, and then recalls that the argument finishes by showing
that some signing `s'` satisfies `λ_max(A_{s'}) ≤ max-root(𝔼_s det(xI - A_s))`.

What was wrong before. The former edition (`mo-215810`) formalized only the literal displayed
inequality between the sum and the uniform average, which differ by the positive scalar `2^(-m)`
and therefore trivially have the same roots. It omitted the substantive interlacing theorem of
Marcus, Spielman and Srivastava (real-rootedness of the expected characteristic polynomial and
existence of a signing whose largest eigenvalue is at most the largest root of the expectation),
as noted in the community review (issue 138365).

What is stated here. For every finite simple graph `G`, writing `avg` for the uniform average
`(2^m)⁻¹ • ∑ s, (signedAdj G s).charpoly` over all `±1` edge signings `s : G.edgeSet → Fin 2`:
1. `avg` splits into linear factors over `ℝ` (real-rootedness).
2. `maxRoot (∑ s, (signedAdj G s).charpoly) = maxRoot avg` (the literal displayed comparison).
3. There exists a signing `s'` such that `maxRoot (signedAdj G s').charpoly ≤ maxRoot avg`
   (the interlacing-families conclusion).

Conventions.
* `signedAdj G s` puts `(-1)^(s e)` on edge `e` and `0` elsewhere, matching `mo-215810`.
* `maxRoot p` is `p.roots.toFinset.max : WithBot ℝ` (`⊥` if `p` has no real roots), matching
  `mo-215810`.
* What is not stated: identifying `avg` with the matching polynomial of `G`, and the
  Heilmann–Lieb upper bound `2 √(d - 1)` for `d`-regular graphs.
-/

namespace OMA.S_mo_215810_c2

/-- The signed adjacency matrix of `G` for the signing `s`: entry `(-1)^(s e)` on the edge `e`,
zero elsewhere. -/
noncomputable def signedAdj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : G.edgeSet → Fin 2) : Matrix V V ℝ :=
  fun u v => if h : G.Adj u v then (-1 : ℝ) ^ (s ⟨s(u, v), (G.mem_edgeSet).2 h⟩ : ℕ) else 0

/-- The largest real root of a real polynomial (`⊥` if there is none). -/
noncomputable def maxRoot (p : Polynomial ℝ) : WithBot ℝ :=
  p.roots.toFinset.max

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let avg := (Fintype.card (G.edgeSet → Fin 2) : ℝ)⁻¹ •
        ∑ s : G.edgeSet → Fin 2, (signedAdj G s).charpoly
      avg.Splits ∧
      maxRoot (∑ s : G.edgeSet → Fin 2, (signedAdj G s).charpoly) = maxRoot avg ∧
      ∃ s' : G.edgeSet → Fin 2,
        maxRoot (signedAdj G s').charpoly ≤ maxRoot avg := by
  sorry

end OMA.S_mo_215810_c2
