-- corrects: mo-193712
import Mathlib

/-!
# Covering a finite G-set with translates of an orbit transversal

The MathOverflow question (https://mathoverflow.net/questions/193712) considers a finite group `G`
acting on a finite set `Ω` with orbits `Ω_1, ..., Ω_k`, defines a transversal `τ` choosing one
element from each orbit, and defines `N(G)` to be the minimum cardinality of a subset `H ⊆ G` such
that `H(τ) = ⋃_{h ∈ H} h • τ = Ω` for some transversal `τ`. Letting `n = |Ω|` and
`m = max_i |Ω_i|`, the question asks to bound/determine `N(G)`, noting `N(G) ≥ m` and the
non-constructive upper bound `N(G) ≤ O(m log n)`, while the answer gives a family of examples with
`N(G) = 2m - 1`.

The earlier edition `mo-193712` was flagged because it only formalized the elementary single-orbit
lower bound `|G · j| ≤ |H|` without even group closure, missing both the general covering upper
bound and the nontrivial lower-bound construction. This correction formalizes all three results:
1. General lower bound: for any finite group `G` acting on a finite set `Ω`, every transversal `τ`
   and covering set `H ⊆ G` satisfies `|G · ω| ≤ |H|` for every `ω ∈ Ω`.
2. General logarithmic upper bound: for any finite group `G` acting on a nonempty finite set `Ω`
   with all orbits of size at most `m` (`1 ≤ m`) and any transversal `τ`, there exists `H ⊆ G`
   covering `Ω` with `|H| ≤ m * (⌊Real.log |Ω|⌋₊ + 1)`.
3. Alex Ravsky's nontrivial lower-bound family (from the MathOverflow answer): for every `ℓ ≥ 2`,
   the elementary abelian 2-group `G = (Fin ℓ → ZMod 2)` acting on the disjoint union
   `Ω = Σ g : {g : G // g ≠ 0}, G / {0, g}` has every orbit of size `m = 2^(ℓ - 1)`, total size
   `n = 2^(ℓ - 1) * (2^ℓ - 1)`, and exact minimum covering size `N(G) = 2^ℓ - 1 = 2m - 1`.

Source: https://mathoverflow.net/questions/193712
-/

namespace OMA.S_mo_193712_c2

/-- A subset `H ⊆ G` covers `Ω` via an orbit-transversal choice `τ` if every `ω : Ω` is of the form
`h • τ (orbit of ω)` for some `h ∈ H`. -/
def Covers {G Ω : Type*} [Group G] [MulAction G Ω]
    (τ : MulAction.orbitRel.Quotient G Ω → Ω) (H : Finset G) : Prop :=
  (∀ q, ⟦τ q⟧ = q) ∧ ∀ ω : Ω, ∃ h ∈ H, ∃ q, h • τ q = ω

/-- Two elements of `Fin ℓ → ZMod 2` are equivalent modulo `{0, g}` if they are equal or differ
by `g`. -/
def cosetSetoid {ℓ : ℕ} (g : Fin ℓ → ZMod 2) : Setoid (Fin ℓ → ZMod 2) where
  r x y := x = y ∨ x = y + g
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · right; ext i; simp only [Pi.add_apply, add_assoc]
          have h2 : g i + g i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) (g i)
          rw [h2, add_zero]
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; ext i; simp only [Pi.add_apply, add_assoc]
          have h2 : g i + g i = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) (g i)
          rw [h2, add_zero] }

/-- Disjoint union of all quotient sets `(Fin ℓ → ZMod 2) / {0, g}` over nonzero `g`. -/
abbrev RavskyOmega (ℓ : ℕ) :=
  Σ g : {g : Fin ℓ → ZMod 2 // g ≠ 0}, Quotient (cosetSetoid g.1)

/-- Action of `Additive`/`Multiplicative` group `Fin ℓ → ZMod 2` on `RavskyOmega ℓ` by translation
in each component. -/
instance ravskyMulAction (ℓ : ℕ) :
    MulAction (Multiplicative (Fin ℓ → ZMod 2)) (RavskyOmega ℓ) where
  smul a x :=
    ⟨x.1, Quotient.liftOn x.2 (fun y => ⟦Multiplicative.toAdd a + y⟧) (by
      rintro y₁ y₂ (rfl | rfl)
      · rfl
      · exact Quotient.sound (Or.inr (by ext i; simp [add_assoc, add_comm, add_left_comm])))⟩
  one_smul x := by
    rcases x with ⟨g, q⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Quotient.inductionOn q fun y => ?_
    change ⟦(0 : Fin ℓ → ZMod 2) + y⟧ = ⟦y⟧
    simp
  mul_smul a b x := by
    rcases x with ⟨g, q⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Quotient.inductionOn q fun y => ?_
    change ⟦(Multiplicative.toAdd a + Multiplicative.toAdd b) + y⟧ =
      ⟦Multiplicative.toAdd a + (Multiplicative.toAdd b + y)⟧
    simp [add_assoc]

theorem main :
    (∀ {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
      (τ : MulAction.orbitRel.Quotient G Ω → Ω) (H : Finset G),
      Covers τ H → ∀ ω : Ω, Nat.card (MulAction.orbit G ω) ≤ H.card) ∧
    (∀ {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω] [MulAction G Ω]
      (m : ℕ), 1 ≤ m → (∀ ω : Ω, Nat.card (MulAction.orbit G ω) ≤ m) →
      ∀ (τ : MulAction.orbitRel.Quotient G Ω → Ω), (∀ q, ⟦τ q⟧ = q) →
      ∃ H : Finset G, Covers τ H ∧
        H.card ≤ m * (Nat.floor (Real.log (Fintype.card Ω : ℝ)) + 1)) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      (∀ ω : RavskyOmega ℓ,
        Nat.card (MulAction.orbit (Multiplicative (Fin ℓ → ZMod 2)) ω) = 2 ^ (ℓ - 1)) ∧
      IsLeast
        {k : ℕ | ∃ (τ : MulAction.orbitRel.Quotient (Multiplicative (Fin ℓ → ZMod 2)) (RavskyOmega ℓ) →
            RavskyOmega ℓ) (H : Finset (Multiplicative (Fin ℓ → ZMod 2))),
          Covers τ H ∧ H.card = k}
        (2 ^ ℓ - 1)) := by
  sorry

end OMA.S_mo_193712_c2
