import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1

/-!
Removing a closed neighborhood of a degree-four vertex.
Credit: @qixingyiguan
In the remaining graph each of the four boundary vertices attaches
through a nonempty clique. All these attachments lie in one component.
H1 is proved without assuming a line-graph realization.
-/
namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H2_R1
open OMA.S_opg_hamiltonian_cycles_in_line_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → IsKConnected G 4 →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, (G.neighborSet v).ncard = 4 →
      let R := {x : V | x ≠ v ∧ ¬ G.Adj v x}
      (G.induce R).Connected ∧ ∀ b, G.Adj v b →
        (∃ x ∈ R, G.Adj b x) ∧
        ∀ x ∈ R, ∀ y ∈ R, G.Adj b x → G.Adj b y → x ≠ y → G.Adj x y)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → IsLineGraph G → IsKConnected G 4 →
    9 ≤ Fintype.card V →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, (G.neighborSet v).ncard = 4) →
    (∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V) →
    (∀ v : V, (G.neighborSet v).ncard = 4 →
      let R := {x : V | x ≠ v ∧ ¬ G.Adj v x}
      (G.induce R).Connected ∧ ∀ b, G.Adj v b →
        (∃ x ∈ R, G.Adj b x) ∧
        ∀ x ∈ R, ∀ y ∈ R, G.Adj b x → G.Adj b y → x ≠ y → G.Adj x y) →
    G.IsHamiltonian

theorem boundary : H1 := by
  classical
  intro V _ _ G size conn claw v deg
  let R := {x : V | x ≠ v ∧ ¬ G.Adj v x}
  let N := G.neighborFinset v
  have nc : N.card = 4 := by
    have h := Set.ncard_coe_finset N
    rw [show (N : Set V) = G.neighborSet v from G.coe_neighborFinset v] at h
    exact h.symm.trans deg
  have outside : ∃ x : V, x ∉ insert v N := by
    by_contra! h
    have le := Finset.card_le_card (show Finset.univ ⊆ insert v N from fun x _ => h x)
    rw [Finset.card_univ] at le
    have := Finset.card_insert_le v N
    omega
  obtain ⟨u, hu⟩ := outside
  have ru : u ∈ R := by simpa [R, N] using hu
  have clique (b : V) (vb : G.Adj v b) (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R)
      (bx : G.Adj b x) (by' : G.Adj b y) (ne : x ≠ y) : G.Adj x y :=
    ((claw b v x y vb.symm bx by' hx.1.symm hy.1.symm ne).resolve_left hx.2).resolve_left hy.2
  have approach (b : V) (vb : G.Adj v b) (x : R) :
      ∃ z : R, (G.induce R).Reachable x z ∧ G.Adj b z.val := by
    let D := N.erase b
    have bn : b ∈ N := (G.mem_neighborFinset v b).mpr vb
    have small : D.card < 4 := by
      rw [show D = N.erase b from rfl, Finset.card_erase_of_mem bn, nc]
      decide
    let U := (D : Set V)ᶜ
    have ub : b ∈ U := fun hb => (Finset.mem_erase.mp hb).1 rfl
    have ux : x.val ∈ U := fun h => x.property.2
      ((G.mem_neighborFinset v x.val).mp (Finset.mem_erase.mp h).2)
    have firstExit {a t : U} (p : (G.induce U).Walk a t) :
        ∀ ha : a.val ∈ R, t.val ∉ R →
          ∃ z : R, (G.induce R).Reachable ⟨a.val, ha⟩ z ∧ G.Adj b z.val := by
      induction p with
      | nil => exact fun ha ht => (ht ha).elim
      | @cons a w t e _ ih =>
        intro ha ht
        have edge : G.Adj a.val w.val := e
        by_cases hw : w.val ∈ R
        · obtain ⟨z, reach, adj⟩ := ih hw ht
          have aw : (G.induce R).Adj ⟨a.val, ha⟩ ⟨w.val, hw⟩ := edge
          exact ⟨z, aw.reachable.trans reach, adj⟩
        have nv : w.val ≠ v := fun eq => ha.2 (eq ▸ edge.symm)
        have vw : G.Adj v w.val := by
          by_contra hn
          exact hw ⟨nv, hn⟩
        have wb : w.val = b := by
          by_contra hn
          exact w.property (Finset.mem_erase.mpr ⟨hn, (G.mem_neighborFinset v w.val).mpr vw⟩)
        exact ⟨⟨a.val, ha⟩, SimpleGraph.Reachable.rfl, wb ▸ edge.symm⟩
    obtain ⟨p⟩ := conn.2 D small ⟨x.val, ux⟩ ⟨b, ub⟩
    exact firstExit p x.property (fun h => h.2 vb)
  constructor
  · obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
    have vb := (G.mem_neighborFinset v b).mp hb
    letI : Nonempty R := ⟨⟨u, ru⟩⟩
    change (G.induce R).Connected
    refine ⟨fun x y => ?_⟩
    obtain ⟨z, xz, bz⟩ := approach b vb x
    obtain ⟨w, yw, bw⟩ := approach b vb y
    have zw : (G.induce R).Reachable z w := by
      by_cases e : z = w
      · subst w
        exact SimpleGraph.Reachable.rfl
      have a : (G.induce R).Adj z w :=
        clique b vb z.val z.property w.val w.property bz bw (fun h => e (Subtype.ext h))
      exact a.reachable
    exact (xz.trans zw).trans yw.symm
  · intro b vb
    obtain ⟨z, _, bz⟩ := approach b vb ⟨u, ru⟩
    exact ⟨⟨z.val, z.property, bz⟩, clique b vb⟩

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1.H2 := by
  intro h1 h2 V _ _ G size line conn n claw low four sparse
  exact h2 V G size line conn n claw low four sparse (h1 V G size conn claw)

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1_H2_R1
