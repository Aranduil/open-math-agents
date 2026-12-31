import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter
public def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))
public def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.TwoStageTransport
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)
variable {d s : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K]
public structure Network (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) where
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ σ.B
  plus_log : log (Fintype.card Plus) ≤ σ.cmask * σ.B
  start : Minus → G d (𝓞 K)
  hub : Plus → G d (𝓞 K)
  via : Matrix D D (𝓞 K)
  leg : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  feeStart : ℝ
  feeHub : Fin σ.N → ℝ
  via_good : Good K P (start ∘ minus) (hub ∘ plus) via feeStart (exp (-σ.lam * σ.B))
  leg_good (i j) : Good K P (hub ∘ plus) (fun x => hub (plus x) * central d (y i j))
    (leg i j) (feeHub i) (exp (-σ.kappa * σ.B))
  cheap (i) : feeHub i + feeStart ≤ σ.zeta * σ.gamma / 4 * q * H i
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Fintype x.D := x.fin
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Nonempty x.D := x.side
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Fintype x.Minus := x.finMinus
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Fintype x.Plus := x.finPlus
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Nonempty x.Minus := x.sideMinus
public instance {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s} {q : ℕ} (x : Network σ H y P q) : Nonempty x.Plus := x.sidePlus
public def Connected (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (shape : Shape d s) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape σ.a q →
    ∃ n : Network σ H y P q, Fintype.card n.D ≤ q ^ e
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open HorizontalPacket NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Real Filter OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)
variable {σ : Scale} {d T q : ℕ}
private theorem degree (f : Fits σ T q) :
    σ.Cstar * T ≤ σ.n * (q : ℝ) / 10000 := by
  have hS := σ.S_pos
  have h : σ.Cstar * (2 * σ.gamma) ≤ 1 / 10000 := by
    unfold Scale.Cstar Scale.gamma
    field_simp
    linarith [σ.hS]
  calc
    _ ≤ σ.Cstar * (2 * σ.gamma * σ.n * q) :=
      mul_le_mul_of_nonneg_left f.hi σ.Cstar_pos.le
    _ = σ.Cstar * (2 * σ.gamma) * (σ.n * (q : ℝ)) := by ring
    _ ≤ (1 / 10000) * (σ.n * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring
private theorem radius (hd : d ≤ σ.S) (f : Fits σ T q) :
    (σ.a + σ.beta * (4 * (d : ℝ)^2)) * σ.n * q ≤ σ.rho * T := by
  have hS := σ.S_pos
  have h₁ : σ.a + σ.beta * (4 * (d : ℝ)^2) ≤
      σ.a + σ.beta * (4 * σ.S^2) := by
    have := σ.beta_pos
    gcongr
  have h₂ : σ.a + σ.beta * (4 * σ.S^2) ≤ σ.rho * σ.gamma := by
    unfold Scale.a Scale.beta Scale.rho Scale.gamma
    field_simp
    nlinarith [σ.hS]
  calc
    _ ≤ σ.rho * σ.gamma * σ.n * q := by
      gcongr
      exact h₁.trans h₂
    _ = σ.rho * (σ.gamma * σ.n * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f.lo σ.rho_pos.le
variable {s : ℕ} [NeZero s] {S : Shape d s}
theorem packet_aspect {p : ℕ} [Fact p.Prime] [NeZero d] {P : Packet (Reduct d s p) p}
    (hd : d ≤ σ.S) (strong : Supports S P σ.a q) :
    log (Fintype.card P.V) ≤ σ.S^5 + log (Fintype.card P.B) := by
  have hV : 0 < (Fintype.card P.V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : 0 < (Fintype.card P.B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS := σ.S_pos
  have ha := σ.a_pos
  have hs : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have bound : log (8 * (d : ℝ)^2 / σ.a) ≤ σ.S^2 := by
    calc
      _ ≤ log (σ.S^10) := by
        apply log_le_log (by positivity)
        rw [div_eq_mul_one_div, σ.inv_a]
        calc
          _ ≤ 8 * σ.S^2 * σ.S^7 := by gcongr
          _ = 8 * σ.S^9 := by ring
          _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
      _ = 10 * log σ.S := by rw [log_pow]; norm_num
      _ ≤ 10 * σ.S^1 := by rw [pow_one]; linarith [log_le_sub_one_of_pos hS]
      _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
  apply le_trans (log_le_log hV strong.dim)
  rw [log_mul (by positivity) hB.ne', log_pow, Nat.cast_pow]
  gcongr
  calc
    _ ≤ (d : ℝ)^3 * σ.S^2 := by
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ σ.S^3 * σ.S^2 := by gcongr
    _ = _ := by ring
theorem packet_size {P : Families d s} (strong : P.Strong S σ.a q) :
    ∃ e : ℕ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Fintype.card (P p).V ≤ p^e := by
  use (d + 1) * d^3
  filter_upwards [eventually_ge_atTop (4 * d^2 * q + 1)] with p hp
  intro inst
  apply (strong p).pop.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p d]
  calc
    _ ≤ (4 * d^2 * q + 1) * p^d := by
      rw [add_mul, one_mul]
      gcongr
      exact one_le_pow₀ (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ hp
theorem masked_decode [NeZero d] {Axis K M : Type} [Fintype Axis] [Field K] [NumberField K]
    {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
    {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (hd : d ≤ σ.S) (f : Fits σ T q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (mask : M → G d (𝓞 K)) (probes : ProbeData K σ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red →
      HasDecode σ.beta (fun i l => (probes.probe i l).map (W.base.comp red)) probes.first
        (P p).π (fun i j m => (P p).F (Unitriangular.map red (mask m * central d (y i j)))) := by
  filter_upwards [Polar.polar mom (NeZero.pos s) f.two_le_q] with p hp
  intro inst red cert
  simp_rw [map_mul, map_central, expr, map_sum, map_mul, map_intCast]
  intro target m
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  exact robust p pol cert (by positivity) (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (degree f) (by positivity))
    σ.beta_pos.le
    (mul_le_mul_of_nonneg_right (radius hd f) (by positivity))
    target (fun j => Unitriangular.map red (mask (m j)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker
theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _
variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}
theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Incompatibility
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt NumberField
open HorizontalPacket Filter Real OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Assembly (Fits)
variable {σ : Scale} {K : Type} [Field K] [NumberField K]
section Height
open Asymptotics
private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1 : ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)
private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)
private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : TransportPrice.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD
end Height
variable {s d : ℕ} [NeZero s] [NeZero d] {Axis : Type} [Fintype Axis]
  {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
  {A : Fin σ.n → Axis → ℤ} {z : Fin σ.N → Axis → 𝓞 K}
  {shape : Shape d s}
section
variable {T q : ℕ} {P : Families d s}
  (net : Network σ H y P q) (fit : Fits σ T q)
  (probes : ProbeData K σ) (scaled : ∀ i, probes.h i = T * H i) (hH : ∀ i, 1 ≤ H i)
open Classical in
private def build : TransportPrice.Data K σ where
  toProbeData := probes
  D := net.D
  Minus := net.Minus
  Plus := net.Plus
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.minus_log
  size_plus := net.plus_log
  R i j := net.leg i j * net.via
  det_ne i j := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
  small i j y' x v := by
    refine (((net.leg_good i j).row.mul net.via_good.row).entry_le v y' x).trans ?_
    rw [scaled, exp_le_exp]
    apply (net.cheap i).trans
    have := σ.n_pos
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = σ.zeta * (σ.gamma * σ.n * q * H i) := by ring
      _ ≤ _ := by
        gcongr
        · exact σ.zeta_pos.le
        · exact zero_le_one.trans (hH i)
        · exact fit.lo
private theorem decodable
    (hd : d ≤ σ.S)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (strong : P.Strong shape σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], Robust (P p) σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
      Certified σ s z T probes red) :
    (build net fit probes scaled hH).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode mom expr hd fit robust net.hub probes
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (build net fit probes scaled hH).Residue p := {
    red := W.base.comp red
    V := (P p).V
    B := (P p).B
    aspect := packet_aspect hd (strong p)
    «π» := (P p).π
    Fminus := fun m => (P p).F (Unitriangular.map red (net.start m))
    Fplus := fun i j m => (P p).F (Unitriangular.map red (net.hub m * central d (y i j)))
    proj_minus := fun _ => (P p).left_inv _
    proj_plus := fun _ _ _ => (P p).left_inv _
    split := split red
    decode := dec red cert }
  exact ⟨inst, witness, sz⟩
end
public theorem clash (price : TransportPrice.NoTransport) (pack : HorizontalPacket.RobustPacketExistence)
    (hs : 2 ≤ s) (hd : d ≤ σ.S) (hH : ∀ i, 1 ≤ H i)
    (mom : Polar.Moments A) (expr : ∀ i j, y i j = ∑ x, (A j x : 𝓞 K) * z i x)
    (conn : Connected σ H y shape) :
    ¬ GivesProbes σ s z H := by
  obtain ⟨h₀, price⟩ := price σ
  obtain ⟨e, nets⟩ := conn
  have packets := pack shape hs σ.a σ.a_pos σ.a_le
  have joint := Assembly.eventually_fit σ (packets.and nets)
  rintro ⟨u, probes⟩
  obtain ⟨T, ⟨d', hd', hr, hc, certs⟩, ⟨q, fit, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2 * e)))).exists
  obtain ⟨net, sz⟩ := make P strong
  refine price K _ ?_ (decodable net fit d' hd' hH hd mom expr strong robust certs)
  refine high _ hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left fit.q_le e)
  · intro i
    change (T : ℝ) ≤ d'.h i
    rw [hd']
    exact le_mul_of_one_le_right (by positivity) (hH i)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Extension
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open NumberField MvPolynomial Encoding
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
private theorem extend (f : 𝓞 L →+* 𝓞 K) :
    ∃ g : L →+* K, ∀ x : 𝓞 L, g x = f x := by
  let h := (algebraMap (𝓞 K) K).comp f
  have hh : ∀ x : Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰, IsUnit (h x) := by
    rintro ⟨x, hx⟩
    change IsUnit (h x)
    obtain ⟨n, hn, rfl⟩ := hx
    rw [eq_intCast, map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))
  exact ⟨IsLocalization.lift hh, IsLocalization.lift_eq hh⟩
theorem encoded_map {s r : ℕ} {y : 𝓞 L} {J B : ℝ} (hy : Encoded s r y J B)
    (f : 𝓞 L →+* 𝓞 K) : Encoded s r (f y) J B := by
  obtain ⟨g, hg⟩ := extend f
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, a, ha, hj⟩ := hy
  refine ⟨D, hs, H, hl, hu, p, hd, hn, fun i => g (a i), ?_, ?_⟩
  · intro i
    obtain ⟨b, c, hc, e, arch⟩ := ha i
    refine ⟨f b, f c, ?_, ?_, ?_⟩
    · have h : (c : L) ≠ 0 := fun he => hc (Subtype.ext he)
      have hf : (f c : K) ≠ 0 := by rw [← hg]; exact (map_ne_zero g).mpr h
      exact fun he => hf (by rw [he]; rfl)
    · rw [← hg, ← hg, ← map_mul, e]
    · intro v
      let w := InfinitePlace.mk (v.embedding.comp g)
      rw [← hg, ← hg, ← v.norm_embedding_eq, ← v.norm_embedding_eq]
      exact arch w
  · intro α hα
    rw [Subsingleton.elim (Int.castRingHom K) (g.comp (Int.castRingHom L)),
      ← hg, ← map_eval₂Hom, hj α hα]
    split <;> simp
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.SignedSums
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open Encoding Real NumberField
private theorem signed_house {L Axis : Type} [Field L] [NumberField L] [Fintype Axis]
    {B : ℝ} {z : Axis → 𝓞 L} {α : Axis → ℤ}
    (hc : Fintype.card Axis ≤ B) (ha : ∀ x, |α x| = 1)
    (hz : ∀ x (v : InfinitePlace L), v (z x : L) ≤ exp (2 * B)) (v : InfinitePlace L) :
    v (((∑ x, (α x : 𝓞 L) * z x : 𝓞 L) : L)) ≤ exp (3 * B) := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _x : Axis, exp (2 * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ha,
        Int.cast_one, one_mul]
      exact (v.norm_embedding_eq _).le.trans (hz x v)
    _ = (Fintype.card Axis : ℝ) * exp (2 * B) := by simp
    _ ≤ exp B * exp (2 * B) :=
      mul_le_mul_of_nonneg_right (hc.trans (by linarith [add_one_le_exp B])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
private theorem bump {L : Type} [Field L] [NumberField L]
    {s r : ℕ} {y : 𝓞 L} {J A B : ℝ} (e : Encoded s r y J A) (h : A ≤ B) :
    Encoded s r y J B := by
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, rest⟩ := e
  exact ⟨D, hs, H, hl, hu.trans h, p, hd, hn.trans (by gcongr), rest⟩
theorem light (h : Encoding.ConstantJetBound) {s : ℕ} (hs : 2 ≤ s) :
    ∃ r : ℕ, 0 < r ∧
    ∀ (k : ℝ), 0 < k → ∀ (Axis : Type) [Fintype Axis] [Nonempty Axis],
      ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
        (f : 𝓞 ℚ →+* 𝓞 K) (y : Axis → 𝓞 ℚ) (z : Axis → 𝓞 K) (H : ℝ),
        (∀ x, f (y x) = z x) →
        (∀ x (v : InfinitePlace ℚ), v (y x : ℚ) ≤ exp (2 * H / k)) →
        C ≤ H →
        1 ≤ H / k ∧
          ∀ α : Axis → ℤ, (∀ x, |α x| = 1) →
            Encoded s r (∑ x, (α x : 𝓞 K) * z x) (3 * (H / k)) (H / k) := by
  obtain ⟨r, hr, A, hA, encode⟩ := h s hs
  refine ⟨r, hr, ?_⟩
  intro k hk Axis _ _
  let n : ℝ := Fintype.card Axis
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := Axis)
  refine ⟨(A + n) * k, ?_⟩
  intro K _ _ f y z H e house hh
  have hb : A + n ≤ H / k := (le_div_iff₀ hk).mpr hh
  have ha : A ≤ H / k := by linarith
  have hc : n ≤ H / k := by linarith
  refine ⟨hn.trans hc, ?_⟩
  intro α hα
  simp_rw [← e, ← map_intCast f, ← map_mul, ← map_sum]
  apply encoded_map
  apply bump _ ha
  exact encode _ _ (by linarith)
    (signed_house hc hα (by rwa [← mul_div_assoc]))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Synchronization
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)
variable {d s : ℕ} [NeZero s] {K : Type} [Field K]
public def Served (shape : Shape d s) (a : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → G d (𝓞 K)) (y : κ → G d (𝓞 K))
    (fee : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape a q →
    ∃ D ≤ q ^ e, Shuttle K P x y (fee q) ℓ D
theorem connect [NeZero d]
    {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
    {shape : Shape d s}
    {Minus Plus : Type} [Fintype Minus] [Fintype Plus] [Nonempty Minus] [Nonempty Plus]
    {start : Minus → G d (𝓞 K)} {hub : Plus → G d (𝓞 K)}
    {feeStart : ℕ → ℝ} {feeHub : Fin σ.N → ℕ → ℝ}
    (h₁ : Served shape σ.a start hub feeStart (exp (-σ.lam * σ.B)))
    (h₂ : ∀ i j, Served shape σ.a hub (fun x => hub x * central d (y i j))
      (feeHub i) (exp (-σ.kappa * σ.B)))
    (budget₁ : log (Fintype.card Minus) ≤ σ.B)
    (budget₂ : log (Fintype.card Plus) ≤ σ.cmask * σ.B)
    (budget : ∀ i q, feeHub i q + feeStart q ≤ σ.zeta * σ.gamma / 4 * q * H i) :
    Connected σ H y shape := by
  obtain ⟨e₀, h₁⟩ := h₁
  choose e he using fun ij : Fin σ.N × Fin σ.n => h₂ ij.1 ij.2
  refine ⟨e₀ + ∑ ij, e ij, ?_⟩
  filter_upwards [h₁, eventually_all.mpr he] with q h₁ he P hp
  obtain ⟨d₀, le₀, sh₀⟩ := h₁ P hp
  choose len le sh using fun ij => he ij P hp
  let D := d₀ * ∏ ij, len ij
  have hD : 0 < D := mul_pos sh₀.pos (Finset.prod_pos fun ij _ => (sh ij).pos)
  have : NeZero D := ⟨hD.ne'⟩
  have dv : d₀ ∣ Fintype.card (Fin D) := by rw [Fintype.card_fin]; exact dvd_mul_right ..
  have dl (ij) : len ij ∣ Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)) _
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (sh₀.left.trans dv)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (sh₀.right.trans dv)
  obtain ⟨via, hv⟩ := (sh₀.ride dv hm hp).forward
  choose leg hl using fun i j => ((sh (i, j)).ride (dl (i, j)) hp hp).forward
  refine ⟨{
    D := Fin D
    Minus, Plus, minus, plus, start, hub, via, leg
    minus_even := hm
    plus_even := hp
    minus_log := budget₁
    plus_log := budget₂
    feeStart := feeStart q
    feeHub := fun i => feeHub i q
    via_good := hv
    leg_good := hl
    cheap := fun i => budget i q }, ?_⟩
  change Fintype.card (Fin D) ≤ _
  rw [Fintype.card_fin, pow_add, ← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul le₀ (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun ij _ => le ij))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Scales
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC Real
public structure Pair (d : ℕ) (S X Y : ℝ) : Prop where
  pos : 0 < d
  plenty : 64 * d ≤ S
  start : X = S ^ 196
  grid : ∃ r : ℕ, Y = (1 + 1 / (8 * d : ℝ)) ^ r * X
  lo : S ^ 214 ≤ Y
  hi : Y ≤ S ^ 215
theorem exists_pair {d : ℕ} {S : ℝ} (hd : 0 < d) (h : 64 * d ≤ S) :
    ∃ X Y, Pair d S X Y := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hS : 1 ≤ S := by linarith
  set c := 1 + 1 / (8 * d : ℝ)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc' : c ≤ S := by
    have : 1 / (8 * d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [c]
    linarith
  obtain ⟨r, hl, hu⟩ := exists_nat_pow_near (one_le_pow₀ (n := 18) hS) hc
  refine ⟨S ^ 196, c ^ (r+1) * S ^ 196, hd, h, rfl, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [show 214 = 18 + 196 from rfl, pow_add]
    gcongr
  · rw [show 215 = 18 + 1 + 196 from rfl, pow_add S (18+1) 196, pow_succ S 18, pow_succ c]
    gcongr
namespace Pair
variable {d : ℕ} {S X Y : ℝ} {σ : Scale}
theorem inScale (p : Pair d S X Y) : d ≤ S := by
  linarith [p.plenty]
theorem one_le (p : Pair d S X Y) : 1 ≤ S :=
  le_trans (by exact_mod_cast p.pos) p.inScale
theorem thresholdX (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ X := by
  rw [p.start, ← pow_mul]
  exact pow_le_pow_right₀ p.one_le (by decide)
theorem thresholdY (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ Y := by
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.one_le (by decide : 7*8 ≤ 214)).trans p.lo
theorem cardThreshold (p : Pair d S X Y) : (d : ℝ) ^ 4 ≤ (S ^ 7) ^ 8 := by
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) p.inScale _).trans
    (pow_le_pow_right₀ p.one_le (by decide))
theorem d_le (p : Pair d S X Y) : d ≤ S ^ 7 :=
  p.inScale.trans (le_self_pow₀ p.one_le (by decide))
theorem Y_nonneg (p : Pair d S X Y) : 0 ≤ Y :=
  le_trans (by have := p.one_le; positivity) p.lo
theorem budgetX (p : Pair d σ.S X Y) : 4 * d ^ 3 * X ≤ σ.B := by
  calc
    _ = 4 * ((d : ℝ) ^ 3 * σ.S ^ 196) := by rw [p.start, mul_assoc]
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 196) := by
      have := σ.S_pos
      gcongr
      exact p.inScale
    _ ≤ σ.S ^ 200 := by
      rw [← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)
theorem budgetY (p : Pair d σ.S X Y) : 4 * d ^ 3 * Y ≤ σ.cmask * σ.B := by
  rw [mul_assoc, Scale.cmask, Scale.B]
  calc
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 215) := by
      have := σ.S_pos
      have := p.Y_nonneg
      gcongr
      · exact p.inScale
      · exact p.hi
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)
theorem leakageX (p : Pair d σ.S X Y) :
    exp (-X / (64 * d)) ≤ exp (-σ.lam * σ.B) := by
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), p.start]
  calc
    _ ≤ σ.lam * σ.B * σ.S :=
      mul_le_mul_of_nonneg_left p.plenty (mul_nonneg σ.lam_pos.le σ.B_pos.le)
    _ = _ := by
      rw [Scale.lam, Scale.B]
      field_simp
theorem leakageY (p : Pair d σ.S X Y) :
    8 * exp (-Y / (64 * d)) ≤ exp (-σ.kappa * σ.B) := by
  have c : 8 ≤ exp 7 := by linarith [add_one_le_exp 7]
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, neg_div, neg_mul, ← sub_eq_add_neg,
    sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
  apply le_trans _ p.lo
  calc
    _ ≤ 8 * σ.S ^ 211 * σ.S := by
      gcongr
      · change 7 + σ.S ^ 211 ≤ _
        linarith only [one_le_pow₀ (n := 211) p.one_le]
      · exact p.plenty
    _ ≤ σ.S ^ 214 := by
      rw [mul_assoc, ← pow_succ]
      exact σ.mul_power_le (by norm_num) (by decide)
end Pair
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.EncodedShifts
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket Filter Real
open Central (box)
open OAI.NumberTheory.ABC.Transport (boxTheorems)
variable {s r : ℕ} [NeZero s]
private theorem fee_budget (z : ℝ) (hz : 0 < z) {X Y C : ℝ} (hY : 0 ≤ Y) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, ∀ H : ℝ, 1 ≤ H / k →
      q * C * (3 * (H / k) + H / k) + q * Y * exp X ≤ z * q * H := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((4 * C + Y * exp X) / z))] with k hk ratio q H h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ q * C * (3 * (H / k) + H / k) + q * Y * exp X * (H / k) := by
      gcongr 1
      exact le_mul_of_one_le_right (by positivity) h
    _ = q * (4 * C + Y * exp X) * (H / k) := by ring
    _ ≤ q * (k * z) * (H / k) := by
      gcongr
      exact (div_le_iff₀ hz).mp ratio
    _ = z * q * H := by field_simp
private theorem expand {σ : Scale} {d : ℕ} (hd : 10 ^ 6 ≤ d)
    (shape : Shape d s) {X Y : ℝ} (p : Pair d σ.S X Y)
    (K : Type) [Field K] [NumberField K] :
    Served shape σ.a (box (𝓞 K) d X) (box _ d Y)
      (fun q => q * Y * exp X) (exp (-σ.lam * σ.B)) := by
  obtain ⟨j, grid⟩ := p.grid
  obtain ⟨e, go⟩ := Transport.Expansion.proved hd σ.a_pos σ.a_le p.d_le σ.inv_a.le
    p.thresholdX j grid
  refine ⟨e, ?_⟩
  filter_upwards [go] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P.onInt hp.onInt
  exact ⟨D, le, (AlgebraicTransport.Shuttle.of_int K (𝓞 K) sh).mono le_rfl p.leakageX⟩
public theorem reach (shift : Central.ShiftBound) (hs : 10 ^ 6 ≤ s) (hr : 0 < r) :
    ∃ d : ℕ, ∃ shape : Shape d s, ∃ _ : NeZero d,
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ σ : Scale, σ.S = S → d ≤ σ.S ∧
          ∀ (K : Type) [Field K] [NumberField K]
            (H : Fin σ.N → ℝ) (y : Fin σ.N → Fin σ.n → 𝓞 K),
            (∀ i, 1 ≤ H i / k) →
            (∀ i j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k)) →
            Connected σ H y shape := by
  obtain ⟨d, hd, shape, translate⟩ := shift s r hs hr
  have : NeZero d := ⟨by omega⟩
  have hd' : 1000 ≤ d := by omega
  refine ⟨d, shape, inferInstance, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (64 * d : ℝ)]
    with S hS plenty
  let σ₀ : Scale := ⟨S, hS, 1, le_rfl⟩
  obtain ⟨X, Y, p⟩ := exists_pair (NeZero.pos d) plenty
  obtain ⟨C, _, shift⟩ := translate σ₀.a_pos σ₀.a_le p.d_le σ₀.inv_a.le p.thresholdY
  filter_upwards [fee_budget (X := X) (C := C) (σ₀.zeta * σ₀.gamma / 4)
    (div_pos (mul_pos σ₀.zeta_pos σ₀.gamma_pos) (by norm_num)) p.Y_nonneg] with k hk
  intro σ hσ
  subst S
  refine ⟨p.inScale, ?_⟩
  intro K _ _ H y hH hy
  apply connect (feeHub := fun i q => q * C * (3 * (H i / k) + H i / k))
    (expand (hs.trans hd) shape p K)
  · intro i j
    obtain ⟨e, he⟩ := shift (mul_nonneg (by norm_num) (zero_le_one.trans (hH i))) (hH i) (hy i j)
    refine ⟨e, ?_⟩
    filter_upwards [he] with q hq P hp
    obtain ⟨D, le, sh⟩ := hq P hp
    exact ⟨D, le, sh.mono le_rfl p.leakageY⟩
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdX)).trans p.budgetX
  · exact (boxTheorems.log_card hd' (p.cardThreshold.trans p.thresholdY)).trans p.budgetY
  · exact fun i q => hk q _ (hH i)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open OAI.NumberTheory.ABC NumberField Filter
private theorem signs {S : ℝ} (hS : 10 ^ 10 ≤ S) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧
      ∃ A : Fin σ.n → Axis → ℤ, (∀ i x, |A i x| = 1) ∧ Polar.Moments A := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀)
  have hQ : 1 + Fintype.card Axis + n₀ < Q := Nat.lt_two_pow_self
  have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨⟨S, hS, Q ^ 2, by omega⟩, rfl, show n₀ ≤ Q ^ 2 by omega, ?_⟩
  exact Polar.signs Q (by omega) ⟨_, rfl⟩ Axis _ (by omega) (dvd_refl _)
public theorem combine (enc : Encoding.ConstantJetBound) (shift : Central.ShiftBound)
    (decks : HorizontalPacket.RobustPacketExistence) (price : TransportPrice.NoTransport) :
    ListObstruction := by
  intro s _ hs
  have hs' : 2 ≤ s := by omega
  obtain ⟨r, hr, boot⟩ := light enc hs'
  obtain ⟨d, shape, inst, reach⟩ := reach shift hs hr
  filter_upwards [eventually_ge_atTop (10 ^ 10), reach] with S hS reach
  filter_upwards [eventually_ge_atTop 1, reach] with k hk reach
  intro Axis _ _ _ n₀
  obtain ⟨σ, hσ, hn, A, hA, mom⟩ := signs hS Axis n₀
  obtain ⟨hd, connect⟩ := reach σ hσ
  have hk' : 0 < (k : ℝ) := by positivity
  obtain ⟨C, boot⟩ := boot k hk' Axis
  refine ⟨σ, hσ, hn, C, ?_⟩
  intro K _ _ z H _ lifts
  let y (i : Fin σ.N) (j : Fin σ.n) := ∑ x, (A j x : 𝓞 K) * z i x
  have hh (i) : 1 ≤ H i / k ∧
      ∀ j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k) := by
    obtain ⟨f, t, e, small, high⟩ := lifts i
    obtain ⟨h, sum⟩ := boot K f t _ _ e small high
    exact ⟨h, fun j => sum _ (hA j)⟩
  have hH (i) : 1 ≤ H i :=
    le_trans (by exact_mod_cast hk) ((one_le_div hk').mp (hh i).1)
  exact clash price decks hs' hd hH mom (fun _ _ => rfl)
    (connect K H y (fun i => (hh i).1) (fun i => (hh i).2))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end


namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJetBound

def H2 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.RobustPacketExistence

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun e p s t => OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.combine e s p t

end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
