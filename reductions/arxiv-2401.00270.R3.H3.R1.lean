import OMAReductions.R_arxiv_2401_00270_R3
import Mathlib

/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
namespace OMA.R_arxiv_2401_00270_R3_H3_R1
open Finset
open scoped Classical ContDiff
private noncomputable def Vb (K : ℕ) (P : Fin K → Finset ℕ) (i : Fin K) : ℝ := ∑ p ∈ (P i).filter Nat.Prime, (1 : ℝ) / p
private noncomputable def dZ (x : ℝ) : ℝ := |x - round x|
private def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}
private noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
private def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}
private noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
private noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ)
    (hX : K = K0) : ℝ :=
  Real.exp (w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))
private def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (hX : K = K0) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) : Prop :=
  (∀ i : Fin K,
    P i = (Finset.range (⌊Real.exp (c * w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (w i) < (p : ℝ))) ∧
  (∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) ∧
  (∀ i : Fin K, Cflat * Real.log L ≤ w i) ∧
  (J : ℝ) ≤ L ^ κ ∧
  1 ≤ Y ∧ BFirst K0 hK0 K J P w hX ≤ cY * Y
private def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (hX : K = K0) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L K J P w hX Y d0 η ψ1 cmp ∧ (∀ i : Fin K, c * w i ≤ L ^ θ) ∧
  Real.log Y ≤ cθ * L ^ θ ∧ cmp = cmpM1 L A0 Y ∧
  (∀ x, |η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → η x = 0) ∧ ψ1 = ψ
private noncomputable def Hnu (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (ψ1 (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 Y ν (t - ν * ((a : ℤ) - b))
private def rawQ (ν : ℤ) (a b : ℕ) (m kk r s : ℤ) : Prop :=
  ∃ h : ℤ, 0 < h ∧ m * kk + ν = a * h ∧ r * s + ν = b * h
private noncomputable def QXi (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin K, Vb K P i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime}, ∑ b : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime},
      (∏ r ∈ (∏ i, (a i).val).primeFactors, ξ r) * (starRingEnd ℂ) ((∏ r ∈ (∏ i, (b i).val).primeFactors, ξ r)) *
        ((η (((∏ i, (a i).val : ℕ) : ℝ) / Y) * η (((∏ i, (b i).val : ℕ) : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν ((∏ i, (a i).val : ℕ)) ((∏ i, (b i).val : ℕ)) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0
private noncomputable def QMaj (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin K, Vb K P i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime}, ∑ b : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime},
      (∏ r ∈ (∏ i, (a i).val).primeFactors, ξ r) * (starRingEnd ℂ) ((∏ r ∈ (∏ i, (b i).val).primeFactors, ξ r)) *
        ((η (((∏ i, (a i).val : ℕ) : ℝ) / Y) * η (((∏ i, (b i).val : ℕ) : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu Y d0 η ψ1 cmp L A0 ν (((∏ i, (b i).val : ℕ) : ℤ) * m * kk - ((∏ i, (a i).val : ℕ) : ℤ) * r * s) ((∏ i, (a i).val : ℕ)) ((∏ i, (b i).val : ℕ))
private def HBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (hX : K = K0) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ K J P w hX Y d0 η ψ1 cmp →
        J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin K, v0 ≤ Vb K P i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi K J P w Y d0 η ψ1 cmp ν M N ξ α β - QMaj K J P w Y d0 η ψ1 cmp (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 K J P w hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
private noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p
private noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n
open Complex in
private def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0
private noncomputable def EngSum (K : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime}, (∏ r ∈ (∏ i, (a i).val).primeFactors, ξ r) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((∏ i, (a i).val : ℕ) : ℤ) ∣ m * kk + ν then γ ((m * kk + ν) / ((∏ i, (a i).val : ℕ) : ℤ)) * α m * β kk else 0
private def EngineBody : Prop :=
  ∀ (c κ θ C D cX : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (K : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (_ : K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          (∀ i : Fin K, P i = (Finset.range (⌊Real.exp (c * w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (w i) < (p : ℝ))) →
          (∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) →
          (∀ i : Fin K, Cflat * Real.log (Real.log x) ≤ w i) →
          (∀ i : Fin K, c * w i ≤ Real.log x ^ θ) →
          x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          Adm x κ M α →
          (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
          (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
          ‖EngSum K P w ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)
private def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))
private def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0
open Complex in
private def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)
private def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)

private abbrev Vec := ℤ × ℤ
private def det (u v : Vec) := u.1 * v.2 - u.2 * v.1
private def Primitive (z : Vec) := Int.gcd z.1 z.2 = 1
private noncomputable def boxPts (A B : ℝ) : Finset Vec :=
  ((Finset.Icc ⌈A⌉ ⌊16*A⌋) ×ˢ (Finset.Icc ⌈B⌉ ⌊2*B⌋)).filter Primitive
private abbrev Sites (K : ℕ) (P : Fin K → Finset ℕ) :=
  (i : Fin K) × {p : ℕ // p ∈ (P i).filter Nat.Prime}
private abbrev Points (K J : ℕ) (P : Fin K → Finset ℕ) (A B : ℝ) :=
  {x : {v : Vec // v ∈ boxPts A B} × Finset (Sites K P) //
    (∀ i : Fin K, (x.2.filter (fun p => p.1 = i)).card = J+1) ∧
    ∀ q ∈ x.2, ((q.2.1 : ℕ) : ℤ) ∣ x.1.1.1}
private noncomputable def envNu (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    d0 / Dd * (if d0 ≤ Dd ∧ (Dd : ℝ) < 2*d0 then 1 else 0) *
    η ((a : ℝ)/Y) * η ((b : ℝ)/Y) * ψ1 (-((((det z z' / Dd : ℤ) : ℝ)/Y)/(ν : ℝ)))
  else 0
private def joinedG {K : ℕ} {P : Fin K → Finset ℕ} (J : ℕ) (G H : Finset (Sites K P)) : Prop :=
  ∀ i : Fin K, ((G ∩ H).filter (fun q => q.1 = i)).card = J
private noncomputable def pairForm (K J : ℕ) (P : Fin K → Finset ℕ)
    (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (f : Points K J P A B → ℂ) (inst : Fintype (Points K J P A B)) : ℂ :=
  letI := inst
  let C := ∏ i : Fin K, Real.sqrt ((Vb K P i ^ (J+1))⁻¹ * ((J+1).factorial : ℝ))
  let edge : ℂ := ↑(∏ i : Fin K, (Vb K P i * ((J : ℝ)+1))⁻¹ : ℝ)
  let mat (x y : Points K J P A B) : ℂ :=
    let G := x.val.2
    let H := y.val.2
    let z := x.val.1.val
    let t := y.val.1.val
    let D := ∏ q ∈ G ∩ H, q.2.val
    let a := ∏ q ∈ H \ G, q.2.val
    let b := ∏ q ∈ G \ H, q.2.val
    let joined := joinedG J G H
    let E : ℂ := envNu Y d0 η ψ1 ν z t D a b
    (if joined then edge * (E * (if det z t / D = ν * ((a : ℤ)-b) then 1 else 0)) else 0) -
    (if joined then edge * (E * cmpNu L A0 Y ν (det z t / D - ν * ((a : ℤ)-b))) else 0)
  ((C^2 : ℝ) : ℂ) * ∑ x, f x * (starRingEnd ℂ) (∑ y, mat x y * f y)
private def KBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (K J : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (hX : K = K0) (Y d0 : ℝ) (η ψ1 : ℝ → ℝ) (cmp : ℤ → ℂ) (A B S : ℝ) (f : Points K J P A B → ℂ) (inst : Fintype (Points K J P A B)),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ K J P w hX Y d0 η ψ1 cmp →
        J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairForm K J P Y d0 η ψ1 (Real.log x) A0 ν A B f inst‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 K J P w hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
private def RootSet (A B : ℝ) (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ) : Set (ℤ × ℤ × ℤ × ℤ) := {q | 1 ≤ q.1 ∧ 1 ≤ q.2.2.1 ∧ 0 ≤ q.2.1 ∧ q.2.1 < q.1 ∧ q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∧ (q.1 : ℝ) / A ∈ I1 ∧ (q.2.2.1 : ℝ) / B ∈ I2 ∧ (q.2.1 : ℝ) / (q.1 : ℝ) ∈ I3 ∧ (q.1 : ZMod S) = g0 0 0 ∧ (q.2.1 : ZMod S) = g0 0 1 ∧ (q.2.2.1 : ZMod S) = g0 1 0 ∧ (q.2.2.2 : ZMod S) = g0 1 1}
private def RootCount : Prop := ∃ C0 : ℝ, ∀ A B : ℝ, 2 ≤ A → 2 ≤ B →
  ∀ S : ℕ, Squarefree S → ∀ g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
  ∀ a1 b1 a2 b2 a3 b3 : ℝ,
    1 ≤ a1 → a1 ≤ b1 → b1 ≤ 16 → 1 ≤ a2 → a2 ≤ b2 → b2 ≤ 16 →
    0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 → ∀ I1 I2 I3 : Set ℝ,
    Set.Ioo a1 b1 ⊆ I1 → I1 ⊆ Set.Icc a1 b1 →
    Set.Ioo a2 b2 ⊆ I2 → I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3 → I3 ⊆ Set.Icc a3 b3 → I3 ⊆ Set.Ico 0 1 →
    (RootSet A B S g0 I1 I2 I3).Finite ∧
    |(Nat.card (RootSet A B S g0 I1 I2 I3) : ℝ) -
      A * B * (b1-a1) * (b2-a2) * (b3-a3) /
        (Real.pi ^ 2 / 6 * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ))| ≤
      C0 * A * B * (S : ℝ)^2 * (min A B) ^ (-(1/100 : ℝ))

/-- 从整系数行列式为 1 的矩阵计数推出算子二次型界。 -/
def H1 : Prop := RootCount → KBound
/-- 加入主弧估计并用 Cauchy–Schwarz 得到双线性界。 -/
def H2 : Prop := HBody → ZBody → MsttBody → EngineBody
/-- 同余类中的格点计数及算子界对加权和的推论。 -/
def H3 : Prop := RootCount ∧ (KBound → HBody)
theorem main : H1 → H2 → H3 → OMA.R_arxiv_2401_00270_R3.H3 :=
  fun h g k => g (k.2 (h k.1))
end OMA.R_arxiv_2401_00270_R3_H3_R1
