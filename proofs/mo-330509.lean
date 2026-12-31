import OMAStatements.S_mo_330509
import Mathlib

open OMA.S_mo_330509 in
theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  have hs : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have h' : ∀ v, G.degree v = 1 := fun v => by
    have := h v
    unfold vertexDegree at this
    convert this
  simp only [h', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  unfold edgeCount
  convert hs.symm
