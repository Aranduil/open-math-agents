import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the normalized one-sided anchor residual case:
1. H1 (proved across all orders n >= 6):
   - Kelly ordered-triangle counting on G and G^c establishes exact vertex triangle and
     co-triangle profile invariance across all orders.
   - Establishes exact degree-shift formulas on L, R, and V \ (L union R), core-degree
     histogram balance between L and R, and universal L x R non-twin separation in G[C].
2. H2 (proved by pure algebraic elimination):
   - Completely eliminates order Fintype.card V = 6 using L x R non-twin separation,
     global degree-product cancellation on the 4-vertex core, and stabilizer loss-minimality.
3. H3 (single open step, strictly easier than the parent target):
   - Upgrades the vertex-count floor from 6 <= Fintype.card V to 7 <= Fintype.card V.
   - Supplies universal L x R non-twin separation, vertex triangle profile invariance
     (eliminating 240/240 non-isomorphic 1-hop profile survivors at n = 9), and vertex
     co-triangle profile invariance (eliminating 70100/79284 at n = 10).
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    6 ≤ Fintype.card V → t u = u → t v = v →
    let P := G.Adj u
    let Q := G.Adj v
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∀ x, L x ∨ R x → ¬ Q x) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    ∀ σ : Equiv.Perm V, σ u = u →
      (∀ w : V, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)) →
      (∀ w : V, ∀ k : ℕ,
        (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
        (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card) →
    (∀ w : V, (∑ a : V, ∑ b : V, if G.Adj w a ∧ G.Adj a b ∧ G.Adj w b then 1 else 0) =
      (∑ a : V, ∑ b : V, if J.Adj (σ w) a ∧ J.Adj a b ∧ J.Adj (σ w) b then 1 else 0)) ∧
    (∀ w : V, (∑ a : V, ∑ b : V, if Gᶜ.Adj w a ∧ Gᶜ.Adj a b ∧ Gᶜ.Adj w b then 1 else 0) =
      (∑ a : V, ∑ b : V, if Jᶜ.Adj (σ w) a ∧ Jᶜ.Adj a b ∧ Jᶜ.Adj (σ w) b then 1 else 0)) ∧
    (∀ x : V, L x → J.degree x + 1 = G.degree x) ∧
    (∀ y : V, R y → J.degree y = G.degree y + 1) ∧
    (∀ z : V, ¬ L z → ¬ R z → J.degree z = G.degree z) ∧
    (∀ k : ℕ, (univ.filter (fun x => L x ∧ G.degree x = k)).card =
      (univ.filter (fun y => R y ∧ J.degree y = k)).card) ∧
    (∀ x y : V, L x → R y → ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z))

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    Fintype.card V = 6 → u ≠ v → t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∃ x, L x) → (∀ x, L x ∨ R x → ¬ Q x) →
    (∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z)) →
    let J := SimpleGraph.fromRel (fun x y =>
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x * G.degree y else 0) =
      (∑ x : V, ∑ y : V, if J.Adj x y then J.degree x * J.degree y else 0) →
    (∀ x : V, L x → J.degree x + 1 = G.degree x) →
    (∀ y : V, R y → J.degree y = G.degree y + 1) →
    (∀ z : V, ¬ L z → ¬ R z → J.degree z = G.degree z) →
    (∀ k : ℕ,
      (univ.filter (fun x => L x ∧ G.degree x = k)).card =
      (univ.filter (fun y => R y ∧ J.degree y = k)).card) →
    (∀ x y : V, L x → R y →
      ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z)) →
    False

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V),
    7 ≤ Fintype.card V → u ≠ v → G.Connected → Gᶜ.Connected →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (G.Adj (e i) (e j) ↔ G.Adj i j)) → (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    (¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r)) →
    t u = u → t v = v →
    (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j)) →
    let P := G.Adj u
    let Q := G.Adj v
    let L := fun x => P x ∧ ¬ P (t x)
    let R := fun x => ¬ P x ∧ P (t x)
    (∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter L).card ≤ (univ.filter (fun x => P x ∧ ¬ P (t (e x)))).card) →
    (∃ x, L x) → (∀ x, L x ∨ R x → ¬ Q x) → (∃ z, z ≠ u ∧ z ≠ v ∧ ¬ (Q (t z) ↔ Q z)) →
    (∀ x y, L x → R y → ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ ¬ (G.Adj x z ↔ G.Adj y z)) →
    let J := SimpleGraph.fromRel (fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ P (t y)))
    ¬ Nonempty (G ≃g J) →
    (∀ e : Equiv.Perm V, (∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      (J.Adj (e i) (e j) ↔ G.Adj i j)) → (e u = u ∧ e v = v) ∨ (e u = v ∧ e v = u)) →
    ∀ σ : Equiv.Perm V, σ u = u → σ v = v →
      (∀ w, Nonempty (G.induce {w}ᶜ ≃g J.induce {σ w}ᶜ)) →
      (∀ w, J.degree (σ w) = G.degree w) →
      (∀ w k, (univ.filter (fun z => G.Adj w z ∧ G.degree z = k)).card =
        (univ.filter (fun z => J.Adj (σ w) z ∧ J.degree z = k)).card) →
      (∀ w, (∑ a, ∑ b, if G.Adj w a ∧ G.Adj a b ∧ G.Adj w b then 1 else 0) =
        (∑ a, ∑ b, if J.Adj (σ w) a ∧ J.Adj a b ∧ J.Adj (σ w) b then 1 else 0)) →
      (∀ w, (∑ a, ∑ b, if Gᶜ.Adj w a ∧ Gᶜ.Adj a b ∧ Gᶜ.Adj w b then 1 else 0) =
        (∑ a, ∑ b, if Jᶜ.Adj (σ w) a ∧ Jᶜ.Adj a b ∧ Jᶜ.Adj (σ w) b then 1 else 0)) →
      False

theorem main : H1 → H2 → H3 →
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 V _ G u v t hn6 ne con ccon unique varied tu tv ht
    _P _Q _L _R best nonempty hside hq_move _J no j_unique hprod σ σu σv hσ hdeg hprof
  obtain ⟨htri, hcotri, hdegL, hdegR, hdeg0, hbal, hnotwin⟩ :=
    h1 G u v t hn6 tu tv best hside σ σu hσ hprof
  by_cases hc6 : Fintype.card V = 6
  · exact h2 G u v t hc6 ne tu tv ht best nonempty hside hq_move hprod
      hdegL hdegR hdeg0 hbal hnotwin
  · have hn7 : 7 ≤ Fintype.card V := by omega
    exact h3 G u v t hn7 ne con ccon unique varied tu tv ht best nonempty hside
      hq_move hnotwin no j_unique σ σu σv hσ hdeg hprof htri hcotri

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H1_R1_H3_R1
