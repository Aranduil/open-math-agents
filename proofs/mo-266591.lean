import OMAStatements.S_mo_266591
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Problem: diameter of a path plus a perfect matching is Ω(log n) (MathOverflow 266591)
-- Proof: the endpoints of walks of length n from u form a set T n u with
-- T (n+1) u = ⋃_{x ~ u} T n x, so |T n u| ≤ 3^n; every vertex lies in some T i v with i ≤ D.

namespace OMA.P266591

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Endpoints of walks of length `n` starting at `u`. -/
def T : ℕ → V → Finset V
  | 0, u => {u}
  | n + 1, u => (G.neighborFinset u).biUnion (T n)

theorem card_T (h : ∀ w, G.degree w ≤ 3) : ∀ n u, (T G n u).card ≤ 3 ^ n := by
  intro n
  induction n with
  | zero => intro u; simp [T]
  | succ n ih =>
    intro u
    calc (T G (n + 1) u).card ≤ ∑ x ∈ G.neighborFinset u, (T G n x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ G.neighborFinset u, 3 ^ n := Finset.sum_le_sum fun x _ => ih x
      _ = G.degree u * 3 ^ n := by
        rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (h u)
      _ = 3 ^ (n + 1) := (pow_succ' 3 n).symm

theorem mem_T : ∀ {u w : V} (p : G.Walk u w), w ∈ T G p.length u := by
  intro u w p
  induction p with
  | nil => simp [T]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    simp only [T, Finset.mem_biUnion]
    exact ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).2 h, ih⟩

end OMA.P266591

open OMA.P266591 in
theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hdeg hwalk
  have hsub : (Finset.univ : Finset V) ⊆ (Finset.range (D + 1)).biUnion (fun i => T G i v) := by
    intro w _
    obtain ⟨p, hp⟩ := hwalk w
    exact Finset.mem_biUnion.2 ⟨p.length, Finset.mem_range.2 (by omega), mem_T G p⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ ((Finset.range (D + 1)).biUnion (fun i => T G i v)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (D + 1), (T G i v).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := Finset.sum_le_sum fun i _ => card_T G hdeg i v
