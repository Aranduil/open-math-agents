import FormalConjectures.Arxiv.«2607.08366».MinModulus
import Mathlib

-- Credit: @kent234535
/-!
Fonollosa's minimum-modulus conjecture (`Arxiv.2607.08366.min_modulus`, R4).
Adapted under Apache License 2.0 from Robert Renneson,
`sidequestbob/fonollosa-minimum-modulus` (https://github.com/sidequestbob/fonollosa-minimum-modulus, Apache-2.0).
See LICENSE for Apache License 2.0.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R4

/-- Classification of double-injective valid residue sets of size `6 ≤ A.card ≤ 55` below `2 ^ A.card`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → A.card ≤ 55 → N < 2 ^ A.card →
    Arxiv.«2607.08366».IsValidMod A →
    Set.InjOn (fun x : ZMod N => x + x) (A : Set (ZMod N)) →
    (N + 1 = 2 ^ A.card ∧ ∃ u v : ZMod N, IsUnit u ∧
      A.image (fun x => u * x + v) = (Finset.range A.card).image (fun i => (2 : ZMod N) ^ i)) ∨
    (Even A.card ∧ ∃ h : ℕ, N = 2 * h ∧ h + 1 = 2 ^ (A.card - 1) ∧
      ∃ u v : ZMod N, IsUnit u ∧
        A.image (fun x => u * x + v) =
          insert (h : ZMod N) (((Finset.range (A.card - 1)).image (fun i => (2 : ZMod N) ^ i)).image (fun x => 2 * x)))

/-- Classification of double-injective valid residue sets of size `56 ≤ A.card ≤ 80` below `2 ^ A.card`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 56 ≤ A.card → A.card ≤ 80 → N < 2 ^ A.card →
    Arxiv.«2607.08366».IsValidMod A →
    Set.InjOn (fun x : ZMod N => x + x) (A : Set (ZMod N)) →
    (N + 1 = 2 ^ A.card ∧ ∃ u v : ZMod N, IsUnit u ∧
      A.image (fun x => u * x + v) = (Finset.range A.card).image (fun i => (2 : ZMod N) ^ i)) ∨
    (Even A.card ∧ ∃ h : ℕ, N = 2 * h ∧ h + 1 = 2 ^ (A.card - 1) ∧
      ∃ u v : ZMod N, IsUnit u ∧
        A.image (fun x => u * x + v) =
          insert (h : ZMod N) (((Finset.range (A.card - 1)).image (fun i => (2 : ZMod N) ^ i)).image (fun x => 2 * x)))

/-- Classification of double-injective valid residue sets of size `81 ≤ A.card ≤ 99` below `2 ^ A.card`. -/
def H3 : Prop :=
  ∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 81 ≤ A.card → A.card ≤ 99 → N < 2 ^ A.card →
    Arxiv.«2607.08366».IsValidMod A →
    Set.InjOn (fun x : ZMod N => x + x) (A : Set (ZMod N)) →
    (N + 1 = 2 ^ A.card ∧ ∃ u v : ZMod N, IsUnit u ∧
      A.image (fun x => u * x + v) = (Finset.range A.card).image (fun i => (2 : ZMod N) ^ i)) ∨
    (Even A.card ∧ ∃ h : ℕ, N = 2 * h ∧ h + 1 = 2 ^ (A.card - 1) ∧
      ∃ u v : ZMod N, IsUnit u ∧
        A.image (fun x => u * x + v) =
          insert (h : ZMod N) (((Finset.range (A.card - 1)).image (fun i => (2 : ZMod N) ^ i)).image (fun x => 2 * x)))

/-- Large-size injective classification (`100 ≤ A.card`) and antipodal descent to Fonollosa's
minimum-modulus lower bound. -/
def H4 : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 6 ≤ A.card → A.card ≤ 99 → N < 2 ^ A.card →
    Arxiv.«2607.08366».IsValidMod A →
    Set.InjOn (fun x : ZMod N => x + x) (A : Set (ZMod N)) →
    (N + 1 = 2 ^ A.card ∧ ∃ u v : ZMod N, IsUnit u ∧
      A.image (fun x => u * x + v) = (Finset.range A.card).image (fun i => (2 : ZMod N) ^ i)) ∨
    (Even A.card ∧ ∃ h : ℕ, N = 2 * h ∧ h + 1 = 2 ^ (A.card - 1) ∧
      ∃ u v : ZMod N, IsUnit u ∧
        A.image (fun x => u * x + v) =
          insert (h : ZMod N) (((Finset.range (A.card - 1)).image (fun i => (2 : ZMod N) ^ i)).image (fun x => 2 * x)))) →
    ∀ n N : ℕ, 2 ≤ n → 0 < N → N < Arxiv.«2607.08366».minModulus n →
      ∀ A : Finset (ZMod N), A.card = n → ¬ Arxiv.«2607.08366».IsValidMod A

theorem main : H1 → H2 → H3 → H4 → type_of% @Arxiv.«2607.08366».min_modulus := by
  intro h1 h2 h3 h4
  apply h4
  intro N A hN hlo hhi hshort hval hinj
  by_cases h55 : A.card ≤ 55
  · exact h1 N A hN hlo h55 hshort hval hinj
  · by_cases h80 : A.card ≤ 80
    · exact h2 N A hN (by omega) h80 hshort hval hinj
    · exact h3 N A hN (by omega) hhi hshort hval hinj

end OMA.R_Arxiv_2607_08366_min_modulus_R4
