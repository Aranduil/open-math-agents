import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @dchaplinsky

/-!
# Odd two-orbit graphs and dyadic subdivisions

This reduction isolates two local graph constructions. Each asks for either a short
cycle (length at most 64), or a uniform subdivision of one of two smaller marked
graphs. Neither asks for a cycle of unbounded length. The two graph types can
alternate, so the proof proceeds by simultaneous induction on the group order.

The approach follows Derek Blair's odd bi-Cayley argument (27 November 2026).
In a marked quotient one seeks three equal-length paths arranged as a theta or
a barbell. Lift their union and suppress the interiors. A theta gives three
matchings between the two fibres. A barbell gives a matching and two rail steps.
Repeated matchings or a trivial loop already give a short cycle. Otherwise
restrict to a connected component on a subgroup of the kernel. We use left
multiplications throughout, equivalent to right multiplications by inversion.

The paths in the two hypotheses are indexed by directed edges. Their half-open
parts may meet at their initial vertices, or on reversal of an edge. A cycle
of length at least four never uses both directions of an edge. The lemma
`expandCycle` implements this point for arbitrary graphs.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph

lemma cycleNext {q : ℕ} [NeZero q] (hq : 1 < q) (i j : Fin q) :
    (cycleGraph q).Adj i j ↔ i = j + 1 ∨ j = i + 1 := by
  have one : (1 : Fin q).val = 1 := (Fin.val_one' q).trans (Nat.mod_eq_of_lt hq)
  have diff (a b : Fin q) : (a-b).val = 1 ↔ a = b + 1 := by
    rw [← sub_eq_iff_eq_add', Fin.ext_iff, one]
  rw [cycleGraph_adj', diff, diff]

/-- Expand an injective cycle along paths of common positive length. -/
theorem expandCycle {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (cyc : cycleGraph n ⊑ G)
    (P : V → V → ℕ → W)
    (step : ∀ a b, G.Adj a b → ∀ i < m, H.Adj (P a b i) (P a b (i+1)))
    (join : ∀ a b c, G.Adj a b → G.Adj b c → P a b m = P b c 0)
    (sep : ∀ a b c d, G.Adj a b → G.Adj c d → ∀ i < m, ∀ j < m,
      P a b i = P c d j → (a = c ∧ i = j) ∨ (a = d ∧ b = c)) :
    cycleGraph (n*m) ⊑ H := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  have hn' : 1 < n := by omega
  have hnm : 1 < n*m := hn'.trans_le (Nat.le_mul_of_pos_right _ hm)
  have one : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hn')
  have one' : (1 : Fin (n*m)).val = 1 :=
    (Fin.val_one' (n*m)).trans (Nat.mod_eq_of_lt hnm)
  obtain ⟨C⟩ := cyc
  have edge (i : Fin n) : G.Adj (C i) (C (i+1)) :=
    C.toHom.map_adj ((cycleNext hn' i (i+1)).mpr (Or.inr rfl))
  let E : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let F : Fin (n*m) → W := fun x =>
    P (C (E.symm x).1) (C ((E.symm x).1 + 1)) (E.symm x).2.val
  have valF (i : Fin n) (r : Fin m) :
      F (E (i,r)) = P (C i) (C (i+1)) r.val := by
    simp only [F, Equiv.symm_apply_apply]
  have next (x : Fin (n*m)) : H.Adj (F x) (F (x+1)) := by
    obtain ⟨⟨i,r⟩, rfl⟩ := E.surjective x
    have path := step _ _ (edge i) r.val r.isLt
    by_cases h : r.val + 1 < m
    · let u : Fin m := ⟨r.val+1,h⟩
      have succ : E (i,r) + 1 = E (i,u) := by
        apply Fin.ext
        rw [Fin.val_add, one']
        have lt := (E (i,u)).isLt
        change r.val + 1 + m*i.val < n*m at lt
        change (r.val + m*i.val + 1) % (n*m) = r.val + 1 + m*i.val
        rw [add_right_comm, Nat.mod_eq_of_lt lt]
      rw [succ, valF, valF]
      exact path
    · have hlast : r.val + 1 = m := by omega
      have succ : E (i,r) + 1 = E (i+1, 0) := by
        apply Fin.ext
        rw [Fin.val_add, one']
        change (r.val + m*i.val + 1) % (n*m) = 0 + m*(i+1).val
        rw [zero_add, Fin.val_add, one, ← Nat.mul_mod_mul_left, Nat.mul_comm n m,
          Nat.mul_add, Nat.mul_one, add_right_comm, hlast, Nat.add_comm m]
      rw [hlast, join _ _ _ (edge i) (edge (i+1))] at path
      rw [succ, valF, valF]
      exact path
  have inj : Function.Injective F := by
    intro x y he
    obtain ⟨⟨i,r⟩, rfl⟩ := E.surjective x
    obtain ⟨⟨j,s⟩, rfl⟩ := E.surjective y
    rw [valF, valF] at he
    rcases sep _ _ _ _ (edge i) (edge j) _ r.isLt _ s.isLt he with ⟨a,b⟩ | ⟨a,b⟩
    · have ij : i = j := C.injective a
      have rs : r = s := Fin.ext b
      rw [ij, rs]
    · have h₁ : i = j + 1 := C.injective a
      have h₂ : i + 1 = j := C.injective b
      have h₃ : (1 : Fin n) + 1 = 0 := by
        apply add_left_cancel (a := i)
        rw [← add_assoc, h₂, ← h₁, add_zero]
      have h₄ := congrArg Fin.val h₃
      rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Fin.val_zero] at h₄
      omega
  refine ⟨⟨⟨F, ?_⟩, inj⟩⟩
  intro i j h
  rcases (cycleNext hnm i j).mp h with rfl | rfl
  · exact (next j).symm
  · exact next i

/-- Find a short cycle or a dyadic subdivision in a three-port Haar graph. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G) (X : SimpleGraph (Bool × G)),
    Subgroup.closure ({a, b} : Set G) = ⊤ → Odd (Nat.card G) → a ≠ 1 → b ≠ 1 →
    (a ≠ b ∧ X = SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))) →
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X) ∨
    (∃ (B : Type) (_ : Group B) (_ : Fintype B) (x y : B) (Y : SimpleGraph (Bool × B)),
      Subgroup.closure ({x, y} : Set B) = ⊤ ∧ Odd (Nat.card B) ∧ x ≠ 1 ∧ y ≠ 1 ∧
      ((x ≠ y ∧ Y = SimpleGraph.fromRel (fun u v : Bool × B =>
            u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2))) ∨
          (Y = SimpleGraph.fromRel (fun u v : Bool × B =>
            (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
            (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2)))) ∧
      ∃ (l r : ℕ), 1 ≤ l ∧ l ≤ 5 ∧ Odd r ∧ 3 * 2 ^ l ≤ 2 * r + 1 ∧
        (l = 5 → 90 ≤ r) ∧ r * Nat.card B ≤ Nat.card G ∧
        ∃ P : (Bool × B) → (Bool × B) → ℕ → (Bool × G),
          (∀ u v, Y.Adj u v → ∀ i < 2 ^ l, X.Adj (P u v i) (P u v (i+1))) ∧
          (∀ u v w, Y.Adj u v → Y.Adj v w → P u v (2 ^ l) = P v w 0) ∧
          (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < 2 ^ l, ∀ j < 2 ^ l,
            P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)))

/-- Find a short cycle or a dyadic subdivision in two matched rails. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G) (X : SimpleGraph (Bool × G)),
    Subgroup.closure ({a, b} : Set G) = ⊤ → Odd (Nat.card G) → a ≠ 1 → b ≠ 1 →
    (X = SimpleGraph.fromRel (fun u v : Bool × G =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))) →
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X) ∨
    (∃ (B : Type) (_ : Group B) (_ : Fintype B) (x y : B) (Y : SimpleGraph (Bool × B)),
      Subgroup.closure ({x, y} : Set B) = ⊤ ∧ Odd (Nat.card B) ∧ x ≠ 1 ∧ y ≠ 1 ∧
      ((x ≠ y ∧ Y = SimpleGraph.fromRel (fun u v : Bool × B =>
            u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = x * u.2 ∨ v.2 = y * u.2))) ∨
          (Y = SimpleGraph.fromRel (fun u v : Bool × B =>
            (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
            (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2)))) ∧
      ∃ (l r : ℕ), 1 ≤ l ∧ l ≤ 5 ∧ Odd r ∧ 3 * 2 ^ l ≤ 2 * r + 1 ∧
        (l = 5 → 90 ≤ r) ∧ r * Nat.card B ≤ Nat.card G ∧
        ∃ P : (Bool × B) → (Bool × B) → ℕ → (Bool × G),
          (∀ u v, Y.Adj u v → ∀ i < 2 ^ l, X.Adj (P u v i) (P u v (i+1))) ∧
          (∀ u v w, Y.Adj u v → Y.Adj v w → P u v (2 ^ l) = P v w 0) ∧
          (∀ u v w z, Y.Adj u v → Y.Adj w z → ∀ i < 2 ^ l, ∀ j < 2 ^ l,
            P u v i = P w z j → (u = w ∧ i = j) ∨ (u = z ∧ v = w)))

/-- An equal theta or barbell of size 2^l uses 3 * 2^l - 1 vertices in the
two layers over a quotient of odd order r. The size-32 construction only
arises over affine groups with at least 90 elements. -/
lemma scaleBound {l r : ℕ} (h₁ : 1 ≤ l) (h₂ : l ≤ 5) (ho : Odd r)
    (hc : 3 * 2 ^ l ≤ 2 * r + 1) (ha : l = 5 → 90 ≤ r) :
    5 ^ l ≤ r ^ 2 := by
  obtain ⟨s, hs⟩ := ho
  have aux (b : ℕ) (hb : b ≤ r) : b ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hb 2
  interval_cases l
  · exact le_trans (by decide : 5 ^ 1 ≤ (3:ℕ) ^ 2) (aux 3 (by omega))
  · exact le_trans (by decide : 5 ^ 2 ≤ (7:ℕ) ^ 2) (aux 7 (by omega))
  · exact le_trans (by decide : 5 ^ 3 ≤ (13:ℕ) ^ 2) (aux 13 (by omega))
  · exact le_trans (by decide : 5 ^ 4 ≤ (25:ℕ) ^ 2) (aux 25 (by omega))
  · exact le_trans (by decide : 5 ^ 5 ≤ (90:ℕ) ^ 2) (aux 90 (ha rfl))

/-- The arithmetic bound is equivalent to length at most
2 times the group order raised to log(4)/log(5). -/
theorem dyadicBound (haar : H1) (rails : H2) (N : ℕ) :
  ∀ (G : Type) [Group G] [Fintype G] (a b : G) (X : SimpleGraph (Bool × G)),
    Subgroup.closure ({a, b} : Set G) = ⊤ → Odd (Nat.card G) → a ≠ 1 → b ≠ 1 →
    ((a ≠ b ∧ X = SimpleGraph.fromRel (fun u v : Bool × G =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))) ∨
    (X = SimpleGraph.fromRel (fun u v : Bool × G =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2)))) →
    Nat.card G = N →
    ∃ k : ℕ, 2 ≤ k ∧ 5 ^ k ≤ 5 * Nat.card G ^ 2 ∧ cycleGraph (2 ^ k) ⊑ X := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro G _ _ a b X gen odd ha hb shape hN
    rcases Or.elim shape (haar G a b X gen odd ha hb) (rails G a b X gen odd ha hb) with
      ⟨k, hk, _, bound, cyc⟩ |
      ⟨B, instG, instF, x, y, Y, genB, oddB, hx, hy, mark, l, r, hl, hu, hr, hc, haff, hsize,
        P, step, join, sep⟩
    · exact ⟨k, hk, bound, cyc⟩
    have hr2 : 2 ≤ r := by
      have hpow : 2 ^ 1 ≤ (2:ℕ) ^ l := Nat.pow_le_pow_right (by decide) hl
      omega
    have smaller : Nat.card B < N := by
      have pos : 0 < Nat.card B := Nat.card_pos
      have h := Nat.mul_le_mul_right (Nat.card B) hr2
      omega
    obtain ⟨k, hk, bound, cyc⟩ :=
      ih (Nat.card B) smaller B x y Y genB oddB hx hy mark rfl
    refine ⟨k+l, by omega, ?_, ?_⟩
    · rw [pow_add]
      calc
        _ ≤ 5 * Nat.card B ^ 2 * r ^ 2 :=
          Nat.mul_le_mul bound (scaleBound hl hu hr hc haff)
        _ = 5 * (r * Nat.card B) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hsize 2)
    · rw [pow_add]
      have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      exact expandCycle h4 (by positivity) cyc P step join sep

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro haar rails G _ _ a b gen _ odd _ ha hb hab _ _ _ _
  let X := SimpleGraph.fromRel (fun u v : Bool × G =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))
  obtain ⟨k, hk, _, cyc⟩ :=
    dyadicBound haar rails _ G a b X gen odd ha hb (Or.inl ⟨hab, rfl⟩) rfl
  exact ⟨k, hk, cyc⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
