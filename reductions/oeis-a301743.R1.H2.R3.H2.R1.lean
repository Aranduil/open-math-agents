import OMAReductions.R_oeis_a301743_R1_H2_R3
import Mathlib.Tactic

/-!
# A301743. Prefix shift on a marker class and nonzero right extensions

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The terminal-pattern peeling reduction and guarded-cut theorem are from
`OMAReductions.R_oeis_a301743_R1_H2_R3` (PR #400589), building on
@bjquinn (PR #385781).

Reduces the open hypothesis `OMA.R_oeis_a301743_R1_H2_R3.H2` (exact
whole-term shift closure on a terminal marker class) to two strictly
weaker, orthogonal components:
1. `H1`: marker-class **prefix** shift closure — deleting the leading
   digit and following zeroes of a term ending in `w` produces a word
   that appears merely as a *prefix* of some term (not necessarily an
   exact whole term).
2. `H2`: one-digit nonzero right-extensibility — every nonempty prefix
   of an observed term admits at least one nonzero right extension in
   some post-seed term (`k' ≥ 12`), preventing prefixes from locking
   permanently into trailing zeroes.

Applying `OMA.R_oeis_a301743_R1_H2_R3.guarded_cut` upgrades the guarded
post-seed extension into an exact earlier term equal to the shifted word.
-/

namespace OMA.R_oeis_a301743_R1_H2_R3_H2_R1
open OMA.S_oeis_a301743

/-- Marker-class prefix exposure: there is a nonempty decimal suffix `w`
such that peeling the leading digit and any immediately following zeroes
from any term ending in `w` yields a prefix of some term of `a`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∃ w : List ℕ, w ≠ [] ∧ (∀ t ∈ w, t < 10) ∧
      ∀ i p d z e u, (Nat.digits 10 (a i)).reverse = p ++ w →
        (Nat.digits 10 (a i)).reverse = d :: (z ++ e :: u) →
        (∀ t ∈ z, t = 0) → e ≠ 0 → ∃ k, e :: u <+: (Nat.digits 10 (a k)).reverse

/-- Nonzero right-extensibility: every nonempty decimal prefix of a term
of `a` eventually reappears as a prefix followed by at least one nonzero
digit inside a post-seed term (`k' ≥ 12`). -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ k v, v ≠ [] → v <+: (Nat.digits 10 (a k)).reverse →
      ∃ k' ≥ 12, ∃ g, g ≠ 0 ∧ v ++ [g] <+: (Nat.digits 10 (a k')).reverse

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R3.H2 := by
  intro hpre hext a ha hv
  obtain ⟨w, hne, hw, shift⟩ := hpre a ha hv
  refine ⟨w, hne, hw, ?_⟩
  intro i p d z e u hp hd hz he
  obtain ⟨k, hk⟩ := shift i p d z e u hp hd hz he
  obtain ⟨k', hk'12, g, hg, t, ht⟩ := hext a ha hv k (e :: u) (List.cons_ne_nil e u) hk
  have hdig : ∀ x ∈ (e :: u).reverse, x < 10 := by
    intro x hx
    have hx' : x ∈ e :: u := List.mem_reverse.mp hx
    have hmem : x ∈ (Nat.digits 10 (a i)).reverse := by
      rw [hd]
      exact List.mem_cons_of_mem d (List.mem_append_right z hx')
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hmem)
  have hlast : ∀ h : (e :: u).reverse ≠ [], (e :: u).reverse.getLast h ≠ 0 := by
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using he
  let m := Nat.ofDigits 10 (e :: u).reverse
  have hDm : (Nat.digits 10 m).reverse = e :: u := by
    dsimp only [m]
    rw [Nat.digits_ofDigits 10 (by decide : 1 < 10) _ hdig hlast, List.reverse_reverse]
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.digits_zero, List.reverse_nil] at hDm
    exact List.cons_ne_nil e u hDm.symm
  have hsplit : (Nat.digits 10 (a k')).reverse = (Nat.digits 10 m).reverse ++ g :: t := by
    rw [hDm, ← ht]
    simp [List.append_assoc]
  obtain ⟨j, _, hj⟩ :=
    OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv hk'12 hm_pos hg hsplit
  exact ⟨j, by rw [hj, hDm]⟩

end OMA.R_oeis_a301743_R1_H2_R3_H2_R1
