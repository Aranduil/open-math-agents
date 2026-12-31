import OMAStatements.S_mo_161287

namespace OMA.R_mo_161287_R1

open OMA.S_mo_161287

/-- The extremal ratio for planar graphs without a four-clique. -/
def H1 : Prop := IsLeast planarRatios (1 / 4 : ℝ)

/-- Unit-distance graphs in a Euclidean plane have no four-clique. -/
def H2 : Prop := ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Plane),
  (∀ a b, G.Adj a b → dist (p a) (p b) = 1) → G.CliqueFree 4

/-- The equilateral triangle realizes the matchstick ratio one third. -/
def H3 : Prop := (1 / 3 : ℝ) ∈ matchstickRatios

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_161287.main := by
  intro planar unit triangle
  refine ⟨planar, ?_, triangle⟩
  intro r hr
  obtain ⟨n, G, hn, ⟨p, hp, hUnit⟩, heq⟩ := hr
  exact planar.2 ⟨n, G, hn, unit n G p hUnit, ⟨p, hp⟩, heq⟩

end OMA.R_mo_161287_R1
