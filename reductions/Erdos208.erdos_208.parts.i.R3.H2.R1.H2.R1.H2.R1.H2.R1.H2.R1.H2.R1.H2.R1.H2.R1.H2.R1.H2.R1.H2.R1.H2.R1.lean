import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
public structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
  D : Type
  Minus : Type
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))
namespace Data
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Fintype x.D := x.finD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : DecidableEq x.D := x.decD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Nonempty x.D := x.inhD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Fintype x.Minus := x.finMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : DecidableEq x.Minus := x.decMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Nonempty x.Minus := x.inhMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Fintype x.Plus := x.finPlus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : DecidableEq x.Plus := x.decPlus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (x : Data K σ) : Nonempty x.Plus := x.inhPlus
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : Fintype x.V := x.finV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : Fintype x.B := x.finB
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : DecidableEq x.V := x.decV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : DecidableEq x.B := x.decB
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : Nonempty x.V := x.inhV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (x : d.Residue p) : Nonempty x.B := x.inhB
variable (d : Data K σ)
public def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e
public def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i
end Data
public def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end


namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.ABC._milestoneProp_12 → OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.NoTransport

def H2 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.NoTransport → Gap208.Grid → Gap208.Compression → Gap208.Sparse

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun price finish grid bound cold stable arith neighbor cable names block height =>
    finish (price (height cold arith neighbor cable names (block stable arith))) grid bound

end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
