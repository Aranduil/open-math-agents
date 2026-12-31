import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Data.ENNReal.Real

/-!
# Is the optimal randomized Canadian Traveller ratio k + o(k)?

Source: https://lefttosolve.com/p/is-the-optimal-randomized-canadian-traveller-ratio-k-o-k-p-0109
Background: https://doi.org/10.1016/j.ipl.2007.10.004
Credit: @Stevesgt40

We use the proposal's equivalent uniform epsilon formulation. A map has numbered
vertices and separately numbered roads, so parallel roads remain distinguishable.
The two orientations of a road have the same length and closure status.
-/

namespace OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109

open scoped ENNReal
noncomputable section

structure RoadMap where
  n : ℕ
  m : ℕ
  src : Fin n
  dst : Fin n
  distinct : src ≠ dst
  leftEnd : Fin m → Fin n
  rightEnd : Fin m → Fin n
  length : Fin m → ℚ
  positive : ∀ e, 0 < length e

variable (G : RoadMap)

def incident (v : Fin G.n) (e : Fin G.m) : Prop :=
  v = G.leftEnd e ∨ v = G.rightEnd e

def otherEnd (v : Fin G.n) (e : Fin G.m) : Fin G.n :=
  if v = G.leftEnd e then G.rightEnd e else G.leftEnd e

/-- All and only the closed roads incident to the current vertex. -/
def observe (F : Finset (Fin G.m)) (v : Fin G.n) : Finset (Fin G.m) :=
  F.filter fun e => v = G.leftEnd e ∨ v = G.rightEnd e

def available (v : Fin G.n) (seen : Finset (Fin G.m)) (e : Fin G.m) : Prop :=
  incident G v e ∧ e ∉ seen

/-- Past steps in reverse order. Each records the departure vertex,
the closures seen there and the road actually taken. -/
abbrev History := List (Fin G.n × Finset (Fin G.m) × Fin G.m)

abbrev Rule := History G → Fin G.n → Finset (Fin G.m) → Fin G.m

/-- A feasible run always has a move before arrival, since one can retrace
the last road, and feasibility guarantees an initial move. -/
def Policy := {a : Rule G // ∀ h v seen, (∃ e, available G v seen e) →
  available G v seen (a h v seen)}

/-- The empty list ends a journey exactly at the destination. The optional
rule is absent when considering all offline routes for the benchmark. -/
def arrives (F : Finset (Fin G.m)) (a : Option (Rule G)) :
    Fin G.n → History G → List (Fin G.m) → Prop
  | v, _, [] => v = G.dst
  | v, h, e :: es =>
    v ≠ G.dst ∧ available G v (observe G F v) e ∧
    (∀ r, a = some r → r h v (observe G F v) = e) ∧
    arrives F a (otherEnd G v e) ((v, observe G F v, e) :: h) es

def reachable (F : Finset (Fin G.m)) : Prop :=
  ∃ es, arrives G F none G.src [] es

def cost (es : List (Fin G.m)) : ℝ≥0∞ :=
  ENNReal.ofReal (((es.map G.length).sum : ℚ) : ℝ)

/-- With no rule this is the shortest open distance. With a fixed rule
there is at most one first-arrival list. The infimum of the empty set is infinity. -/
def distance (F : Finset (Fin G.m)) (a : Option (Rule G)) : ℝ≥0∞ :=
  sInf {d | ∃ es, arrives G F a G.src [] es ∧ d = cost G es}

/-- Sampling one entire policy couples all decisions through private randomness.
Discrete laws suffice even for arbitrary random tapes. For this fixed finite map
each tape induces a vector indexed by the finitely many feasible closure sets,
recording a finite first-arrival road list or nonarrival for each. The vectors
form a countable set. Choosing one representative policy per realised vector
and assigning it the vector's probability preserves every expected cost.
Conversely a traveller can sample a policy before the first observation. -/
def expected (A : PMF (Policy G)) (F : Finset (Fin G.m)) : ℝ≥0∞ :=
  ∑' a : Policy G, A a * distance G F (some a.val)

/-- A single law chosen using the public input must work against every feasible
fixed closure set. Only the traveller's randomness is averaged. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ M : RoadMap, reachable M ∅ →
      ∃ A : PMF (Policy M), ∀ F : Finset (Fin M.m), F.card ≤ k → reachable M F →
        expected M A F ≤ ENNReal.ofReal ((1 + ε) * (k : ℝ)) * distance M F none := by
  sorry

end
end OMA.S_is_the_optimal_randomized_canadian_traveller_ratio_k_o_k_p_0109
