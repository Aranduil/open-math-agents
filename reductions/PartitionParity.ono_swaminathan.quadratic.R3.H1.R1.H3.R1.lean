import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1
import Mathlib

/-!
先用水平六的坐标给出二次、三次对应，再用二次对应分离剩余类。
后两步处理两处坏素数与 Faber 级数的对数导数。
-/

open UpperHalfPlane
open scoped Nat LaurentSeries

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1

def H1 : Prop :=
  let U : ℍ → ℂ := fun z =>
    (ModularForm.eta z * ModularForm.eta (2 * (z : ℂ)) /
      (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
  let C := fun (d : ℕ) (x : ℂ) =>
    ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
      (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧ x = U z + 4 + 81 / U z
  ∀ D : ℕ, 1 < D → D % 24 = 23 →
    ∀ S : Finset ℂ, (∀ x, x ∈ S ↔ C D x) → S.Nonempty ∧
    ∃ (x y : S → ℂ) (σ τ : Equiv.Perm S), ∀ i,
      let t := x i * y i ^ 2
      let w := x (τ i) * y (τ i) ^ 2
      x i ≠ 0 ∧ y i ≠ 0 ∧ x i + y i = x i*y i + 9 ∧
      i.val = x i*y i + 4 + 81 / (x i*y i) ∧
      x i ^ 2 * y i = x (σ i) * y (σ i) ^ 2 ∧ x (σ i) ≠ y i ∧
      (t + 27)*(t + 3)^3 / t = (w + 27)*(w + 243)^3 / w^3

def H2 : Prop :=
  ∀ S : Finset ℂ, (∃ (x y : S → ℂ) (σ τ : Equiv.Perm S), ∀ i,
      let t := x i * y i ^ 2
      let w := x (τ i) * y (τ i) ^ 2
      x i ≠ 0 ∧ y i ≠ 0 ∧ x i + y i = x i*y i + 9 ∧
      i.val = x i*y i + 4 + 81 / (x i*y i) ∧
      x i ^ 2 * y i = x (σ i) * y (σ i) ^ 2 ∧ x (σ i) ≠ y i ∧
      (t + 27)*(t + 3)^3 / t = (w + 27)*(w + 243)^3 / w^3) →
    ∃ (V : ValuationSubring ℂ) (_ : CharP (IsLocalRing.ResidueField V) 2)
      (r : S → V) (a : S → IsLocalRing.ResidueField V) (e g : Equiv.Perm S),
      Function.Injective (fun i => a i + (a i)⁻¹) ∧
      ∀ i, (r i).val = i.val ∧ IsLocalRing.residue V (r i) = a i + (a i)⁻¹ ∧
        a i ≠ 0 ∧ a i ≠ 1 ∧ a (e i) = a i ^ 2 ∧
        (a i + 1)^4 / a i = (a (g i) + 1)^4 / a (g i)^3

def H3 : Prop :=
  let B := PowerSeries.pentagonalSeries ℂ
  let R := B * ((B.expand 3 (by decide)).invOfUnit 1)
  let W := B.expand 3 (by decide) * B.invOfUnit 1
  let L := R^4 * (R.expand 2 (by decide))^4 + 4 * PowerSeries.X +
    81 * PowerSeries.X^2 * (W^4 * (W.expand 2 (by decide))^4)
  let F := fun (m : ℕ) (x : ℂ) => PowerSeries.coeff m
    ((L - PowerSeries.X * PowerSeries.derivative ℂ L) *
      (L - PowerSeries.C x * PowerSeries.X).invOfUnit 1)
  let B := PowerSeries.pentagonalSeries (ZMod 2)
  let R := B * ((B.expand 3 (by decide)).invOfUnit 1)
  let W := B.expand 3 (by decide) * B.invOfUnit 1
  let L := R^12 + PowerSeries.X^2 * W^12
  let P := fun (n : ℕ) => PowerSeries.coeff n
    ((PowerSeries.map Polynomial.C (L - PowerSeries.X * PowerSeries.derivative (ZMod 2) L)) *
      (PowerSeries.map Polynomial.C L - PowerSeries.C Polynomial.X * PowerSeries.X).invOfUnit 1)
  ∀ S : Finset ℂ, (∃ (V : ValuationSubring ℂ) (_ : CharP (IsLocalRing.ResidueField V) 2)
      (r : S → V) (a : S → IsLocalRing.ResidueField V) (e g : Equiv.Perm S),
      Function.Injective (fun i => a i + (a i)⁻¹) ∧
      ∀ i, (r i).val = i.val ∧ IsLocalRing.residue V (r i) = a i + (a i)⁻¹ ∧
        a i ≠ 0 ∧ a i ≠ 1 ∧ a (e i) = a i ^ 2 ∧
        (a i + 1)^4 / a i = (a (g i) + 1)^4 / a (g i)^3) →
    ∀ f : ℕ → ZMod 2, f 0 = 0 → (∀ n : ℕ, 0 < n → ∃ k : ℤ,
      (∑ x ∈ S, F (ordCompl[3] (ordCompl[2] n)) x) = (k : ℂ) ∧ (k : ZMod 2) = f n) →
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2)
      (v : S → K) (e : Equiv.Perm S), Function.Injective v ∧
      (∀ i, v i ≠ 0 ∧ v (e i) = v i ^ 2) ∧
      ∀ n : ℕ, 0 < n → ∑ i : S, (P n).eval₂ (ZMod.castHom (dvd_refl 2) K) (v i) =
        (ZMod.castHom (dvd_refl 2) K) (f n)

def H4 : Prop :=
  let B := PowerSeries.pentagonalSeries (ZMod 2)
  let R := B * ((B.expand 3 (by decide)).invOfUnit 1)
  let W := B.expand 3 (by decide) * B.invOfUnit 1
  let L := R^12 + PowerSeries.X^2 * W^12
  let P := fun (n : ℕ) => PowerSeries.coeff n
    ((PowerSeries.map Polynomial.C (L - PowerSeries.X * PowerSeries.derivative (ZMod 2) L)) *
      (PowerSeries.map Polynomial.C L - PowerSeries.C Polynomial.X * PowerSeries.X).invOfUnit 1)
  let E : (ZMod 2)⸨X⸩ := PowerSeries.mk fun n =>
    (∑ d ∈ n.divisors, (d : ZMod 2)) +
      (if 3 ∣ n then ∑ d ∈ (n/3).divisors, (d : ZMod 2) else 0)
  let t := E⁻¹ - 1
  ∀ S : Finset ℂ, S.Nonempty → ∀ f : ℕ → ZMod 2, f 0 = 0 → (∃ (K : Type) (_ : Field K) (_ : CharP K 2)
      (v : S → K) (e : Equiv.Perm S), Function.Injective v ∧
      (∀ i, v i ≠ 0 ∧ v (e i) = v i ^ 2) ∧
      ∀ n : ℕ, 0 < n → ∑ i : S, (P n).eval₂ (ZMod.castHom (dvd_refl 2) K) (v i) =
        (ZMod.castHom (dvd_refl 2) K) (f n)) →
    let A : (ZMod 2)⸨X⸩ := PowerSeries.mk f
    ∃ G : Polynomial (ZMod 2), G.Separable ∧ 0 < G.natDegree ∧
    G.eval 0 ≠ 0 ∧ G.eval 1 ≠ 0 ∧
    A = Polynomial.aeval t (Polynomial.X * G.derivative) / Polynomial.aeval t G


theorem main : H1 → H2 → H3 → H4 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1.H3 := by
  intro geo lift transfer logder
  dsimp only [OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1.H3]
  intro D hd _ hmod S hS f h0 hf
  obtain ⟨hs,h⟩ := geo D hd hmod S hS
  exact logder S hs f h0 (transfer S (lift S h) f h0 hf)

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1
