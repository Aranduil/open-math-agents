-- corrects: arxiv-2001.06995
import Mathlib

/-!
Disjoint representatives for cyclic designs with full block orbits.
Source: https://arxiv.org/abs/2001.06995 (Conjecture 3)
Formalization: AI-generated

This is a restricted variant with k ≥ 3 and no short orbits, not the
unrestricted conjecture. The literal version allowing short orbits fails:
doubling a cyclic Steiner triple system of order v ≡ 3 mod 6 gives
(v − 3)/3 full orbit copies and two short orbit copies. Disjoint
representatives would require v + 3 points.
Each index below specifies one full orbit, allowing repeated copies.
No symmetry or avoidance of zero is imposed.
-/

namespace OMA.S_arxiv_2001_06995_c2

def translate {v : ℕ} (a : ZMod v) (B : Finset (ZMod v)) : Finset (ZMod v) :=
  B.map (Equiv.addRight a).toEmbedding

def FullDesign {v r : ℕ} [NeZero v] (k l : ℕ)
    (B : Fin r → Finset (ZMod v)) : Prop :=
  (∀ i, (B i).card = k) ∧
  (∀ i, Function.Injective (fun t => translate t (B i))) ∧
  ∀ x y : ZMod v, x ≠ y →
    (Finset.univ.filter (fun z : Fin r × ZMod v =>
      x ∈ translate z.2 (B z.1) ∧ y ∈ translate z.2 (B z.1))).card = l

theorem main :
    ∀ k l : ℕ, 3 ≤ k → 1 ≤ l → l < k →
      ∃ v₀ : ℕ, k ≤ v₀ ∧ ∀ (v : ℕ) [NeZero v], v₀ ≤ v →
        ∀ (r : ℕ) (B : Fin r → Finset (ZMod v)), FullDesign k l B →
          ∃ t : Fin r → ZMod v,
            Pairwise (fun i j => Disjoint (translate (t i) (B i)) (translate (t j) (B j))) := by
  sorry

end OMA.S_arxiv_2001_06995_c2
