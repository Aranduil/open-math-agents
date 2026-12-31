import OMAStatements.S_self_orthogonal_mds_codes_length_q_plus_one
import Mathlib

/-!
Structural reduction of `self-orthogonal-mds-codes-length-q-plus-one`
(Shu Liu, arXiv:2611.30048v2, Conjecture 1).

We isolate the extended Generalized Reed-Solomon (GRS) subcode regime (`H1`)
from the genuinely non-GRS MDS code regime (`H2`), while establishing basic
cardinality, weight, and subcode-monotonicity lemmas for Euclidean
self-orthogonal codes over `GaloisField p m`.
-/

namespace OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2

open OMA.S_self_orthogonal_mds_codes_length_q_plus_one

lemma card_galoisField_eq {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card (GaloisField p m) = p ^ m := by
  simpa using GaloisField.card p m hm.ne'

lemma isSelfOrthogonal_of_le {F : Type} [Field F] {n : ℕ}
    {C₁ C₂ : Submodule F (Fin n → F)} (hle : C₁ ≤ C₂) (hC₂ : IsSelfOrthogonal C₂) :
    IsSelfOrthogonal C₁ :=
  fun u hu v hv => hC₂ u (hle hu) v (hle hv)

lemma weight_eq_card_filter {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) :
    weight v = (Finset.univ.filter fun i : Fin n => v i ≠ 0).card := by
  unfold weight
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- Extended GRS impossibility: for every odd prime power `q = p^m >= 25` (`m >= 2`),
no Euclidean self-orthogonal code of length `q + 1` over `GaloisField p m` contains
the `(q - 1) / 2` generator rows of an extended GRS code with nonzero column multipliers. -/
def H1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ m → 25 ≤ p ^ m →
    ∀ (a : Fin (p ^ m) ≃ GaloisField p m) (v : Fin (p ^ m + 1) → GaloisField p m),
      (∀ i, v i ≠ 0) →
      ¬ ∃ C : Submodule (GaloisField p m) (Fin (p ^ m + 1) → GaloisField p m),
        IsSelfOrthogonal C ∧
        ∀ r : Fin ((p ^ m - 1) / 2),
          (fun i : Fin (p ^ m + 1) =>
            if h : i.val < p ^ m then v i * (a ⟨i.val, h⟩) ^ r.val
            else if r.val + 1 = (p ^ m - 1) / 2 then v i else 0) ∈ C

/-- Non-GRS MDS frontier: no self-orthogonal MDS code of length `q + 1` and
dimension `(q - 1) / 2` over `GaloisField p m` (`p != 2`, `m >= 2`, `q >= 25`)
avoids containing any `(q - 1) / 2`-row extended GRS generator family. -/
def H2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ m → 25 ≤ p ^ m →
    ¬ ∃ C : Submodule (GaloisField p m) (Fin (p ^ m + 1) → GaloisField p m),
      Module.finrank (GaloisField p m) C = (p ^ m - 1) / 2 ∧
      IsMDS C ∧ IsSelfOrthogonal C ∧
      ¬ ∃ (a : Fin (p ^ m) ≃ GaloisField p m) (v : Fin (p ^ m + 1) → GaloisField p m),
        (∀ i, v i ≠ 0) ∧
        ∀ r : Fin ((p ^ m - 1) / 2),
          (fun i : Fin (p ^ m + 1) =>
            if h : i.val < p ^ m then v i * (a ⟨i.val, h⟩) ^ r.val
            else if r.val + 1 = (p ^ m - 1) / 2 then v i else 0) ∈ C

theorem main : H1 → H2 → type_of% @OMA.S_self_orthogonal_mds_codes_length_q_plus_one.main := by
  intro h1 h2 p m hp hp2 hm hq
  rintro ⟨C, hdim, hmds, horth⟩
  by_cases hgrs :
      ∃ (a : Fin (p ^ m) ≃ GaloisField p m) (v : Fin (p ^ m + 1) → GaloisField p m),
        (∀ i, v i ≠ 0) ∧
        ∀ r : Fin ((p ^ m - 1) / 2),
          (fun i : Fin (p ^ m + 1) =>
            if h : i.val < p ^ m then v i * (a ⟨i.val, h⟩) ^ r.val
            else if r.val + 1 = (p ^ m - 1) / 2 then v i else 0) ∈ C
  · rcases hgrs with ⟨a, v, hv, hmem⟩
    exact h1 p m hp2 hm hq a v hv ⟨C, horth, hmem⟩
  · exact h2 p m hp2 hm hq ⟨C, hdim, hmds, horth, hgrs⟩

end OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2
