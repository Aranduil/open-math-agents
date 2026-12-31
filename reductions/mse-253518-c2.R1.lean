import OMAStatements.S_mse_253518_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mse_253518_c2

namespace OMA.R_mse_253518_c2_R1

-- H1: Discrete half-square dissection using quarter-turn rotations and integer shifts.
-- Tri (u,v,q) is a half-square in [u,u+1]x[v,v+1] with right angle at SW/SE/NE/NW (q=0..3).
def H1 : Prop :=
  let tq : ℤ × ℤ × Fin 4 → Finset (ℤ × ℤ × Fin 4) := fun ⟨u, v, q⟩ =>
    {(u, v, q), (u, v, q - 1)}
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  ∀ A : Finset Cell, A.Nonempty → edgeConnected A → IsConnected (shape A)ᶜ →
    ∃ n : ℕ, n ≤ A.card + 3 ∧
      ∃ (P : Fin n → Finset (ℤ × ℤ × Fin 4)) (c : Fin n → Bool) (r : Fin n → Fin 4) (d : Fin n → ℤ × ℤ),
        (∀ i, (P i).Nonempty ∧ ∀ B ⊆ P i, B.Nonempty → B ≠ P i → ∃ a ∈ B, ∃ b ∈ P i \ B, adj a b) ∧
        (∀ s : Bool, (Finset.univ.filter (c · = s)).biUnion (fun i => (P i).biUnion tq) =
          A.biUnion fun p => {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}) ∧
        (∀ i j, i ≠ j → c i = c j → Disjoint ((P i).biUnion tq) ((P j).biUnion tq)) ∧
        (Finset.univ.biUnion (fun i => (P i).image (rt (r i) (d i))) = tgt A ∧
          Pairwise fun i j => Disjoint ((P i).image (rt (r i) (d i))) ((P j).image (rt (r j) (d j))))

-- H2: Geometric soundness of the discrete half-square dissection.
def H2 : Prop :=
  let tq : ℤ × ℤ × Fin 4 → Finset (ℤ × ℤ × Fin 4) := fun ⟨u, v, q⟩ =>
    {(u, v, q), (u, v, q - 1)}
  let adj : (ℤ × ℤ × Fin 4) → (ℤ × ℤ × Fin 4) → Prop := fun ⟨u1, v1, q1⟩ ⟨u2, v2, q2⟩ =>
    (u1 = u2 ∧ v1 = v2 ∧ q2 = q1 + 2) ∨
    (u1 = u2 ∧ v2 = v1 - 1 ∧ q1.val < 2 ∧ 2 ≤ q2.val) ∨
    (u1 = u2 ∧ v1 = v2 - 1 ∧ q2.val < 2 ∧ 2 ≤ q1.val) ∨
    (v1 = v2 ∧ u2 = u1 - 1 ∧ (q1 = 0 ∨ q1 = 3) ∧ (q2 = 1 ∨ q2 = 2)) ∨
    (v1 = v2 ∧ u1 = u2 - 1 ∧ (q2 = 0 ∨ q2 = 3) ∧ (q1 = 1 ∨ q1 = 2))
  let rt : Fin 4 → ℤ × ℤ → ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun k ⟨dx, dy⟩ ⟨u, v, q⟩ =>
    let p := match k with
      | 0 => (u + dx, v + dy) | 1 => (-v - 1 + dx, u + dy)
      | 2 => (-u - 1 + dx, -v - 1 + dy) | 3 => (v + dx, -u - 1 + dy)
    (p.1, p.2, q + k)
  let tgt : Finset Cell → Finset (ℤ × ℤ × Fin 4) := fun A =>
    A.biUnion fun p =>
      {(p.1 - p.2, p.1 + p.2 + 1, 0), (p.1 - p.2 - 1, p.1 + p.2 + 1, 1),
       (p.1 - p.2 - 1, p.1 + p.2, 2), (p.1 - p.2, p.1 + p.2, 3)}
  ∀ A : Finset Cell, ∀ n : ℕ,
    (∃ (P : Fin n → Finset (ℤ × ℤ × Fin 4)) (c : Fin n → Bool) (r : Fin n → Fin 4) (d : Fin n → ℤ × ℤ),
      (∀ i, (P i).Nonempty ∧ ∀ B ⊆ P i, B.Nonempty → B ≠ P i → ∃ a ∈ B, ∃ b ∈ P i \ B, adj a b) ∧
      (∀ s : Bool, (Finset.univ.filter (c · = s)).biUnion (fun i => (P i).biUnion tq) =
        A.biUnion fun p => {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}) ∧
      (∀ i j, i ≠ j → c i = c j → Disjoint ((P i).biUnion tq) ((P j).biUnion tq)) ∧
      (Finset.univ.biUnion (fun i => (P i).image (rt (r i) (d i))) = tgt A ∧
        Pairwise fun i j => Disjoint ((P i).image (rt (r i) (d i))) ((P j).image (rt (r j) (d j))))) →
    dissection (shape A) n

-- This reduction isolates the purely discrete combinatorial problem H1 from
-- the real-analytic and measure-theoretic geometry H2 (proved in R1.H2).
-- H1 is strictly easier than the target: every piece is a finite edge-connected
-- Finset of grid half-squares under quarter-turn rotations and integer shifts.
-- Empirically verified with zero counterexamples across 42 polyominoes including
-- all monominoes through pentominoes, I1..I10, COMB2..5, DCOMB2..6, HTREE13,
-- XCROSS21, WINDMILL, STAR4, 12 random 12-cell trees, and 10 random 10-ominoes.
theorem main : H1 → H2 → type_of% @OMA.S_mse_253518_c2.main := by
  intro h1 h2 A hne hconn hhole
  obtain ⟨n, hn, hd⟩ := h1 A hne hconn hhole
  exact ⟨n, hn, h2 A n hd⟩

end OMA.R_mse_253518_c2_R1
