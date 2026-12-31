import OMAReductions.R_arxiv_2401_00270_R3_H3_R1
import Mathlib

open Finset in
private theorem Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (u : α → β)
    (hi : Set.InjOn u ↑s) (hs : s.image u ⊆ t) (h : ∀ x ∈ s, f x ≤ g (u x))
    (hn : ∀ y ∈ t, y ∉ s.image u → 0 ≤ g y) : ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  apply le_trans (sum_le_sum h)
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hs hn
private theorem finite_le_infty (n : ℕ) : (n:WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)
/- Fourier 变换的衰减界取自 Mathlib 4.35.0 的 FourierTransformDeriv，适配 4.33.1。
Copyright (c) 2024 David Loeffler. Apache 2.0.
Authors: Alex Kontorovich, David Loeffler, Heather Macbeth, Sébastien Gouëzel. -/
section
open MeasureTheory Complex Real FourierTransform
private theorem norm_ft (f : ℝ → ℂ) (u : ℝ) : ‖𝓕 f u‖ ≤ ∫ v, ‖f v‖ := by
  rw [Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [Circle.norm_smul]
  exact le_rfl
private theorem ft_decay {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (h'f : ∀ k ≤ 2, Integrable (iteratedDeriv k f)) (u : ℝ) :
    (1 + u ^ 2) * ‖𝓕 f u‖ ≤
      (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ := by
  rw [one_add_mul]
  apply add_le_add (norm_ft f u)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc
    _ = (2 * π * |u|) ^ 2 * ‖𝓕 f u‖ := by rw [mul_pow, sq_abs]; ring
    _ = ‖𝓕 (iteratedDeriv 2 f) u‖ := by
      have hc : ContDiff ℝ ((2:ℕ) : ℕ∞) f := by norm_num; exact hf
      rw [Real.fourier_iteratedDeriv hc (fun k hk ↦ h'f k (mod_cast hk)) le_rfl, norm_smul, norm_pow]
      simp [abs_of_nonneg pi_nonneg]
    _ ≤ _ := norm_ft _ u
end
/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
section
namespace Reg
open Matrix
structure Setup where
  K : ℕ
  J : ℕ
  S : Type
  [fS : Fintype S]
  [dS : DecidableEq S]
  band : S → Fin K
  L : S → Type
  [fL : ∀ p, Fintype (L p)]
  [dL : ∀ p, DecidableEq (L p)]
  [neL : ∀ p, Nonempty (L p)]
  Pos : Type
  [fPos : Fintype Pos]
  [dPos : DecidableEq Pos]
  root : Pos
  line : Pos → (p : S) → L p
  V : Fin K → ℝ
instance (D : Setup) : Fintype D.S := D.fS
instance (D : Setup) : DecidableEq D.S := D.dS
instance (D : Setup) (p : D.S) : Fintype (D.L p) := D.fL p
instance (D : Setup) (p : D.S) : DecidableEq (D.L p) := D.dL p
instance (D : Setup) (p : D.S) : Nonempty (D.L p) := D.neL p
instance (D : Setup) : Fintype D.Pos := D.fPos
instance (D : Setup) : DecidableEq D.Pos := D.dPos
variable (D : Setup)
def IsG (G : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (G.filter (fun p => D.band p = i)).card = D.J + 1
instance (G : Finset D.S) : Decidable (IsG D G) := by unfold IsG; infer_instance
abbrev State : Type := {x : D.Pos × Finset D.S // IsG D x.2}
def pos {D : Setup} (s : State D) : D.Pos := s.1.1
def grp {D : Setup} (s : State D) : Finset D.S := s.1.2
def n (p : D.S) : ℕ := Fintype.card (D.L p)
abbrev Omega : Type := (p : D.S) → D.L p
def PiOm (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  diagonal (fun s => if ∀ p ∈ grp s, ω p = D.line (pos s) p then 1 else 0)
noncomputable def C : ℝ :=
  ∏ i : Fin D.K, Real.sqrt ((D.V i ^ (D.J + 1))⁻¹ * ((D.J + 1).factorial : ℝ))
def Aom (AAA : Matrix (State D) (State D) ℂ) (ω : Omega D) : Matrix (State D) (State D) ℂ :=
  PiOm D ω * AAA * PiOm D ω
def Joined (s t : State D) : Prop :=
  ∀ i : Fin D.K, ((grp s ∩ grp t).filter (fun p => D.band p = i)).card = D.J
noncomputable def normSq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2
end Reg
end
section
namespace Dirty
open Reg Matrix
variable (D : Setup)
open Classical in
noncomputable def AAAof (good : State D → Prop) (κ : State D → State D → ℂ) :
    Matrix (State D) (State D) ℂ := fun s t =>
  if Joined D s t ∧ good s ∧ good t then
    ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) * κ s t
  else 0
end Dirty
end
section
namespace Count
abbrev Vec : Type := ℤ × ℤ
def e1 : Vec := (1, 0)
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1
noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)
structure PositionSet (rho : ℝ) where
  points : Finset Vec
  primitive : ∀ z ∈ points, Primitive z
  root_mem : e1 ∈ points
  ratio_bounds : ∀ z ∈ points, ∀ z' ∈ points,
    (1 : ℝ) / 16 ≤ tau rho z' / tau rho z ∧
      tau rho z' / tau rho z ≤ 16
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}
structure CompanionChoice {rho : ℝ} (P : PositionSet rho) where
  w : P.Pos → Vec
  det_one : ∀ z : P.Pos, det z.val (w z) = 1
def w_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : Vec := W.w z
noncomputable def r (rho : ℝ) (z w : Vec) : ℝ :=
  tau rho w / tau rho z
noncomputable def r_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : ℝ :=
  r rho z.val (w_z W z)
end Count
end
section
namespace Dirty
open Reg Count
structure Data where
  K : ℕ
  J : ℕ
  band : Fin K → Finset ℕ
  w : Fin K → ℝ
  ρ : ℝ
  Zz : PositionSet ρ
  W : CompanionChoice Zz
variable (X : Data)
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime
abbrev Site : Type := (i : Fin X.K) × {p : ℕ // p ∈ P X i}
def val {X : Data} (q : Site X) : ℕ := q.2.1
def lineP (p : ℕ) (z : Vec) : Option (ZMod p) :=
  if ((z.2 : ℤ) : ZMod p) = 0 then none else some ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p
noncomputable def setup : Setup where
  K := X.K
  J := X.J
  S := Site X
  band := fun q => q.1
  L := fun q => Option (ZMod q.2.1)
  fL := fun q => by
    haveI : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
    infer_instance
  Pos := X.Zz.Pos
  root := ⟨e1, X.Zz.root_mem⟩
  line := fun z q => lineP q.2.1 z.1
  V := Vb X
noncomputable def Dprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s ∩ grp t, val (X := X) q
noncomputable def aprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp t \ grp s, val (X := X) q
noncomputable def bprod (s t : State (setup X)) : ℕ := ∏ q ∈ grp s \ grp t, val (X := X) q
structure Kern where
  Y : ℝ
  d0 : ℝ
  η : ℝ → ℝ
  ψ1 : ℝ → ℝ
  cmp : ℤ → ℂ
noncomputable def env (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) * k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)
  else 0
noncomputable def Psi (k : Kern) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (env k z z' Dd a b : ℂ) *
    ((if det z z' / Dd = (b : ℤ) - a then 1 else 0) - k.cmp (det z z' / Dd - b + a))
noncomputable def kPsi (k : Kern) (s t : State (setup X)) : ℂ :=
  Psi k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
def IsOmission (G : Finset (Site X)) (Dd : ℕ) : Prop :=
  ∃ o : Fin X.K → Site X, (∀ i, o i ∈ G ∧ (o i).1 = i) ∧
    Dd = ∏ q ∈ G \ Finset.univ.image o, val (X := X) q
noncomputable def rz (s : State (setup X)) : ℝ := r_z X.W (pos s)
def Test1 (k : Kern) (s : State (setup X)) : Prop :=
  ∀ Dd : ℕ, IsOmission X (grp s) Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * rz X s)
def TfTuples (I : Finset (Fin X.K)) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I then ({1} : Finset ℕ) else P X i)
def ZTuples (I : Finset (Fin X.K)) (istar : Fin X.K) : Finset (Fin X.K → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ I ∧ i ≠ istar then P X i else ({1} : Finset ℕ))
def Test2 (s : State (setup X)) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X (grp s) Dd → IsOmission X (grp s) Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * rz X s)
def Good (k : Kern) (s : State (setup X)) : Prop := Test1 X k s ∧ Test2 X s
end Dirty
end
section
namespace ArcsFold.Count
abbrev Vec : Type := ℤ × ℤ
end ArcsFold.Count
namespace ArcsFold.Count
def e1 : Vec := (1, 0)
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Count
end ArcsFold.Count
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Data := _root_.Dirty.Data
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
def P (i : Fin X.K) : Finset ℕ := (X.band i).filter Nat.Prime
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
variable (X : Data)
noncomputable def Vb (i : Fin X.K) : ℝ := ∑ p ∈ P X i, (1 : ℝ) / p
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
abbrev Kern := _root_.Dirty.Kern
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
def M1 (L A0 Y : ℝ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}
end ArcsFold.Dirty
namespace ArcsFold.Dirty
open ArcsFold.Count
noncomputable def cmpM1 (L A0 Y : ℝ) (n : ℤ) : ℂ :=
  ∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
end ArcsFold.Dirty
namespace ArcsFold.ArcsMV
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
end ArcsFold.ArcsMV
namespace ArcsFold.ArcsMV
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)
end ArcsFold.ArcsMV
namespace ArcsFold.ArcsAL
open Complex
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open Complex
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open Complex
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open Complex
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))
end ArcsFold.ArcsAL
namespace ArcsFold.ArcsAL
open ArcsFold.ArcsMV
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)
end ArcsFold.ArcsAL
namespace ArcsFold.Engine
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : ArcsFold.Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))
end ArcsFold.Engine
namespace ArcsFold.Engine
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : ArcsFold.Dirty.Data) (hX : X.K = K0) (k : ArcsFold.Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y
end ArcsFold.Engine
namespace ArcsFold.EngineRoot
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ
end ArcsFold.EngineRoot
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p
end ArcsFold.EngineEnd
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}
end ArcsFold.EngineEnd
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1
end ArcsFold.EngineEnd
namespace ArcsFold.ArcsMJ
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL Complex
noncomputable def Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
    ∑ b : Tup X, sig ρ (aval b) * ((η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I)
noncomputable def Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) : ℂ :=
  Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t
end ArcsFold.ArcsMJ
end
section
namespace ArcsFold.ArcsMJ
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex
def ArcL2BBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bt Bm C Ad cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < Ad →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ| ≤ Real.log x ^ Bm → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)
def ArcL2B : Prop := ArcL2Body → ArcL2BBody
def KerInv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 → ∀ j : ℕ,
    ∃ CF X0 : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Λ) ^ (-(j : ℝ)) * (1 + |s| / Λ) ^ (-(j : ℝ))) ∧
        MeasureTheory.Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          ((ψ0 (X * (w - w')) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
            ((X : ℂ))⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
def ArcIntBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ (j : ℕ) (Cflat0 : ℝ), ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
            Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
            Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
            ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
          K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
def ArcInt : Prop := MvMajBody → ArcL2BBody → ArcIntBody
end ArcsFold.ArcsMJ
end
section
namespace ArcsFold.ArcsMJ
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV Complex MeasureTheory
def GHat : Prop :=
  ∀ η0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ μ : ℝ,
      let g : ℝ → ℂ := fun y => (y * η0 y : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ))
      ∃ gh : ℝ → ℂ,
        (∀ u : ℝ,
          Integrable (fun v : ℝ => g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
          gh u = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, g (Real.exp v) * Complex.exp (-I * (u : ℂ) * (v : ℂ))) ∧
        Integrable gh ∧
        (∫ u : ℝ, ‖gh u‖) ≤ Cg * (1 + |μ|) ^ (2 : ℕ) ∧
        ∀ y : ℝ, 0 < y →
          Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
          g y = ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)
def BlFactor : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 0 ≤ Cflat → 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    ∀ (η0 : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (gh : ℝ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → Integrable gh →
      (∀ y : ℝ, 0 < y →
        Integrable (fun u : ℝ => gh u * (y : ℂ) ^ ((u : ℂ) * I)) ∧
        (y * η0 y : ℝ) * Complex.exp (2 * Real.pi * I * ((μ * y : ℝ) : ℂ)) =
          ∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) →
      let S : Fin X.K → ℝ → ℂ := fun i τ =>
        ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ ArcsFold.Dirty.P X i,
          ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)
      (∀ (i : Fin X.K) (τ : ℝ), ‖S i τ‖ ≤ 1) ∧
      ∀ t : ℝ,
        Integrable (fun u : ℝ => gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
          ∏ i : Fin X.K, S i (t + u)) ∧
        Bl X k.Y η0 μ ρ t =
          ∫ u : ℝ, gh u * (k.Y : ℂ) ^ (-((u : ℂ) * I)) *
            ∏ i : Fin X.K, S i (t + u)
def BlSup : Prop :=
  ∀ η0 : ℝ → ℝ, Continuous η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ∀ (X : Data) (Y μ : ℝ) (ρ : ℕ → ℂ),
      0 < Y → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
      ∀ t : ℝ, ‖Bl X Y η0 μ ρ t‖ ≤ 4 * sSup (Set.range (fun y : ℝ => |η0 y|))
def Pieces : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L θ : ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern),
    2 ≤ c → 1 ≤ Cflat → Real.exp 1 ≤ L →
    BHyp K0 hK0 c κ Cflat cY L X hX k →
    (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) →
    ∀ (ρ : ℕ → ℂ), (∀ p : ℕ, ‖ρ p‖ ≤ 1) → ∀ i : Fin X.K,
      let Pval : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i)
      let Pset : ℕ → Finset ℕ := fun n => (ArcsFold.Dirty.P X i).filter
        (fun p : ℕ => Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n)
      let weight : ℕ → ℕ → ℂ := fun n p =>
        if Pval n ≤ (p : ℝ) then ρ p * (Pval n : ℂ) / (p : ℂ) else 0
      ∃ Iset : Finset ℕ,
        (Iset.card : ℝ) ≤ 2 * L ^ θ ∧
        ArcsFold.Dirty.P X i = Iset.biUnion Pset ∧
        (∀ n ∈ Iset, ∀ m ∈ Iset, n ≠ m → Disjoint (Pset n) (Pset m)) ∧
        (∀ n ∈ Iset,
          0 < Pval n ∧ L ^ Cflat ≤ 2 * Pval n ∧
          Real.log (Pval n) ≤ c * X.w i ∧ Real.log (Pval n) ≤ L ^ θ ∧
          (∀ p ∈ Pset n, p.Prime ∧ Pval n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Pval n) ∧
          (∀ p : ℕ, ‖weight n p‖ ≤ 1) ∧
          (∀ p ∈ Pset n, weight n p = ρ p * (Pval n : ℂ) / (p : ℂ))) ∧
        ∀ τ : ℝ,
          (∑ p ∈ ArcsFold.Dirty.P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
            ∑ n ∈ Iset, ArcsFold.ArcsMV.Ps (Pval n) (Pset n) (weight n) τ
def KDeriv : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∃ (φ0 : ℝ → ℝ) (X0 R : ℝ) (D : ℕ → ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ0 ∧ HasCompactSupport φ0 ∧
      (∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ0 y = 0) ∧
      (∀ y : ℝ, 1 ≤ y → y ≤ 16 → φ0 y = 1) ∧
      1 ≤ X0 ∧ 0 < R ∧ (∀ j1 j2 : ℕ, 0 < D j1 j2) ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K : ℝ → ℝ → ℂ := fun z ζ =>
          (φ0 (Real.exp z) * φ0 (Real.exp (z + ζ / X)) : ℝ) *
          (ψ0 (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) *
          Complex.exp (2 * Real.pi * I *
            ((lam * (X * Real.exp z * (Real.exp (ζ / X) - 1)) : ℝ) : ℂ))
        ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) ∧
        HasCompactSupport (Function.uncurry K) ∧
        tsupport (Function.uncurry K) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R ∧
        ∀ (j1 j2 : ℕ) (z ζ : ℝ),
          ‖iteratedDeriv j1 (fun z' : ℝ =>
              iteratedDeriv j2 (fun ζ' : ℝ => K z' ζ') ζ) z‖ ≤
            D j1 j2 * Λ ^ (j1 + j2)
def ArcIntFit : Prop :=
  ∀ ψ0 : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ0 → HasCompactSupport ψ0 →
    ∀ Bd : ℝ, 0 < Bd → ∀ j : ℕ,
      ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
        1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
              (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
def ArcIntTail : Prop :=
  BlSup → MvMajBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ, 4 < (j : ℝ) → A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
        Integrable (fun p : ℝ × ℝ =>
          if Rcut < |p.1| ∨ M * N * Rcut < |p.2| then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if Rcut < |s| ∨ M * N * Rcut < |t| then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
def ArcIntMain : Prop :=
  ArcL2BBody →
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∀ j : ℕ,
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
          Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
          Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
          ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
        let Rcut : ℝ := Real.log x ^ (Bd + 1)
        Integrable (fun p : ℝ × ℝ =>
          if |p.1| ≤ Rcut ∧ |p.2| ≤ M * N * Rcut then H p.1 p.2 else 0) ∧
        ‖∫ s : ℝ, ∫ t : ℝ,
          if |s| ≤ Rcut ∧ |t| ≤ M * N * Rcut then H s t else 0‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
def ArcL2BAssembly : Prop := GHat → BlFactor → Pieces → ArcL2B
def KerInvAssembly : Prop := KDeriv → KerInv
def ArcIntAssembly : Prop := BlSup → ArcIntTail → ArcIntMain → ArcInt
def FitAssembly : Prop := KerInv → ArcIntFit
end ArcsFold.ArcsMJ
end
section
namespace ArcsFold.Engine
open ArcsFold.Dirty
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
end ArcsFold.Engine
namespace ArcsFold.EngineEnd
open ArcsFold.Dirty ArcsFold.Engine
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))
end ArcsFold.EngineEnd
namespace ArcsFold.EngineHead
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)
end ArcsFold.EngineHead
namespace ArcsFold.ArcsMJ
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot ArcsFold.EngineEnd
  ArcsFold.EngineHead ArcsFold.ArcsAL Complex
def ArcMeas : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), ν ≠ 0 → 0 ≤ L → 0 ≤ Y →
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).real (M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y
def MajBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)
def Maj : Prop := ArcIntFit → ArcIntBody → ArcMeas → MajBody
end ArcsFold.ArcsMJ
end
section
namespace ArcsFold.ArcsMJ
noncomputable def s0Part (q m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => p ∣ q), p ^ m.factorization p
end ArcsFold.ArcsMJ
namespace ArcsFold.MajFoldPins
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ
end ArcsFold.MajFoldPins
end
section
namespace ArcsFold.ArcsMJ
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory
def ArcParam : Prop :=
  ∀ (L A0 Y : ℝ) (ν : ℤ), 1 ≤ L → 0 ≤ A0 → 0 < Y → ν ≠ 0 →
    ∀ θ ∈ M1nu L A0 Y ν,
      ∃ (kk : ℕ) (h n : ℤ) (q : ℕ) (h' : ℤ) (lam : ℝ),
        1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
        |-(ν : ℝ) * θ - (h : ℝ) / kk - n| ≤ 2 * L ^ A0 / Y ∧
        q = ν.natAbs * kk ∧ 1 ≤ q ∧ (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0 ∧
        θ = (h' : ℝ) / q + lam / Y ∧
        |lam| ≤ 2 * L ^ A0 / |(ν : ℝ)| ∧ |lam| ≤ 2 * L ^ A0 ∧
        |(ν : ℝ) * lam| ≤ 2 * L ^ A0 ∧
        ∀ (t a b : ℤ),
          Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
            Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))
def QMajIntegral : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
  let G : ℝ → ℂ := fun θ =>
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ a : Tup X, ∑ b : Tup X,
        sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                  ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
  MeasurableSet (M1nu L A0 k.Y ν) ∧ volume (M1nu L A0 k.Y ν) < ⊤ ∧ Continuous G ∧
    IntegrableOn G (M1nu L A0 k.Y ν) ∧
    BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ ∧
    ‖QMaj X k L A0 ν M N ξ α β‖ ≤
      volume.real (M1nu L A0 k.Y ν) * sSup ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) ∧
    ∀ B : ℝ, 0 ≤ B → (∀ θ ∈ M1nu L A0 k.Y ν, ‖G θ‖ ≤ B) →
      ‖QMaj X k L A0 ν M N ξ α β‖ ≤ volume.real (M1nu L A0 k.Y ν) * B
def S0Split : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (∀ m : ℕ, 1 ≤ m →
      let s0 := ArcsFold.ArcsMJ.s0Part q m
      1 ≤ s0 ∧ s0 ∣ m ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧
        Nat.Coprime (m / s0) q ∧ 1 ≤ m / s0 ∧ s0 * (m / s0) = m ∧
        ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
          Nat.Coprime (m / d) q → d = s0) ∧
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
        (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∀ B : ℕ,
      (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
        (Real.sqrt (d : ℝ))⁻¹) ≤
          ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ∧
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card ∧
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ)
def CharExpand : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ f : (Fin 6 → (ZMod q)ˣ) → ℂ,
    (∀ u, ‖f u‖ ≤ 1) →
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q ^ (6 : ℕ) ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ u : Fin 6 → (ZMod q)ˣ,
        f u = ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (u i : ZMod q)
def SigChar : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (n : ℕ), Squarefree n →
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) ∧
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q)
def AdmConj : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    Adm x κ M (fun m => (starRingEnd ℂ) (α m))
def AdmSupport : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)
def KernelSum : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
    1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
    (∀ i : Fin X.K, 0 < Vb X i) →
    (∀ a : Tup X, Squarefree (aval a)) →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) →
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) →
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        M N q d χm χk α β t *
      Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
          (fun n => (starRingEnd ℂ) (β n)) (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
    (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      let J : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
      Integrable (fun p : ℝ × ℝ => J p.1 p.2) ∧
        (∀ᵐ s : ℝ, Integrable (J s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, J s t)) ∧
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
    (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ) ^ (2 : ℕ) *
        ((Y * M * N : ℝ) : ℂ) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ *
          ∫ s : ℝ, ∫ t : ℝ, H s t
def ArcPointBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 →
    (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E →
    0 < cY → 0 < cθ → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ Cp x0 : ℝ, 0 < Cp ∧ Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
            (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
            RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
            (∀ i : Fin X.K, v0 ≤ Vb X i) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
            (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
              ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
            (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
            let G : ℝ → ℂ := fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
            ∀ θ0 ∈ M1nu (Real.log x) A0 k.Y ν,
              ‖G θ0‖ ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))
def ArcPoint : Prop :=
  ArcParam → S0Split → CharExpand → SigChar → AdmConj → AdmSupport → KernelSum →
    ArcIntFit → ArcIntBody → ArcPointBody
def MajAssembly : Prop := QMajIntegral → ArcPointBody → ArcMeas → MajBody
end ArcsFold.ArcsMJ
end
section
namespace ArcPointGate839.Split
open ArcsFold.ArcsMJ
noncomputable def parts (q B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)
set_option maxHeartbeats 2400000 in
theorem split_filter (hsplit : S0Split) (q B n : ℕ) (hq : 1 ≤ q)
    (hn : 1 ≤ n) (hnB : n ≤ B) (f : ℕ → ℂ) :
    (∑ d ∈ parts q B, if d ∣ n ∧ Nat.Coprime (n / d) q then f d else 0) =
      f (s0Part q n) := by
  classical
  obtain ⟨hs, hsdvd, hsprime, hscop, hsquot, hsmul, hunique⟩ := (hsplit q hq).1 n hn
  have hmem : s0Part q n ∈ parts q B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hs, (Nat.le_of_dvd (by omega) hsdvd).trans hnB⟩, hsprime⟩
  rw [Finset.sum_eq_single (s0Part q n)]
  · exact if_pos ⟨hsdvd, hscop⟩
  · intro d hd hds
    by_cases hm : d ∣ n ∧ Nat.Coprime (n / d) q
    · have heq := hunique d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 hm.1
        (Finset.mem_filter.mp hd).2 hm.2
      exact (hds heq).elim
    · simp only [hm, ite_false]
  · exact fun hnot => (hnot hmem).elim
set_option maxHeartbeats 2400000 in
theorem integer_range (M : ℝ) (hM : 0 ≤ M) (m : ℤ)
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) :
    1 ≤ m.toNat ∧ m.toNat ≤ ⌊2 * M⌋₊ := by
  have hm' := Finset.mem_Icc.mp hm
  constructor
  · omega
  · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * M)).mpr
    have heq : (m.toNat : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    rw [heq]
    exact (by exact_mod_cast hm'.2 : (m : ℝ) ≤ (⌊2 * M⌋ : ℤ)).trans (Int.floor_le _)
end ArcPointGate839.Split
end
section
namespace ArcPointGate839.Threshold
open ArcsFold.ArcsMJ ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd Filter
set_option maxHeartbeats 2400000 in
theorem power_le_exp_eventually (a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ Real.exp (L ^ δ) := by
  have h := ((isLittleO_log_rpow_atTop hδ).const_mul_left a).eventuallyLE
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with L h hL
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  calc
    Real.log L * a ≤ |a * Real.log L| := by simpa [mul_comm] using le_abs_self (a * Real.log L)
    _ ≤ L ^ δ := by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le δ)] using h
set_option maxHeartbeats 2400000 in
theorem thresholds (A0 κ : ℝ) (hκ : κ < 1) (ν : ℤ) :
    ∃ x0 : ℝ, Real.exp 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      2 ≤ Real.log x ∧ |(ν : ℝ)| ≤ Real.log x ∧
      Real.log x ^ (A0 + 1) ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have h := Real.tendsto_log_atTop.eventually (power_le_exp_eventually (A0 + 1) (1 - κ) (by linarith))
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 |(ν : ℝ)|))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and hL)
  refine ⟨max (Real.exp 1) a, le_max_left _ _, fun x hx => ?_⟩
  have hs := ha x ((le_max_right _ _).trans hx)
  exact ⟨(le_max_left _ _).trans hs.2, (le_max_right _ _).trans hs.2, hs.1⟩
set_option maxHeartbeats 2400000 in
theorem arc_scales (L A0 Cflat : ℝ) (ν : ℤ) (q : ℕ) (lam : ℝ)
    (hL : 2 ≤ L) (hν : |(ν : ℝ)| ≤ L) (hC : A0 + 2 ≤ Cflat)
    (hq : (q : ℝ) ≤ |(ν : ℝ)| * L ^ A0)
    (hlam : |lam| ≤ 2 * L ^ A0) (hμ : |(ν : ℝ) * lam| ≤ 2 * L ^ A0) :
    (q : ℝ) ≤ L ^ (A0 + 1) ∧ |lam| ≤ L ^ (A0 + 1) ∧
      |(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧
      |-(ν : ℝ) * lam| ≤ L ^ (A0 + 1) ∧ (q : ℝ) < L ^ Cflat := by
  have hLp : 0 < L := by linarith
  have hadd : L ^ (A0 + 1) = L ^ A0 * L := by rw [Real.rpow_add hLp, Real.rpow_one]
  have htwo : 2 * L ^ A0 ≤ L ^ (A0 + 1) := by
    rw [hadd]
    nlinarith [Real.rpow_pos_of_pos hLp A0]
  have hq' : (q : ℝ) ≤ L ^ (A0 + 1) := by
    rw [hadd]
    exact hq.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg hLp.le A0))
  refine ⟨hq', hlam.trans htwo, hμ.trans htwo, ?_, ?_⟩
  · simpa only [neg_mul, abs_neg] using hμ.trans htwo
  · exact hq'.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))
set_option maxHeartbeats 2400000 in
theorem band_prime_above_q (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hL : 0 < L)
    (q : ℕ) (hq : (q : ℝ) < L ^ Cflat) (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    (q : ℝ) < p := by
  have hband := congrArg (fun S : Finset ℕ => p ∈ S) (hb.1 i)
  have hp' : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  have hp'' : p ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := hband.mp hp'
  have hlow : L ^ Cflat ≤ Real.exp (X.w i) := by
    rw [Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hb.2.2.1 i)
  exact (hq.trans_le hlow).trans (Finset.mem_filter.mp hp'').2.2
end ArcPointGate839.Threshold
end
section
namespace ArcPointGate839.Units
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd
set_option maxHeartbeats 2400000 in
theorem spaced_separation (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hp : ∀ i, 0 < w i) (hs : ∀ i j : Fin K, i.val + 1 = j.val → 8 * c * w i ≤ w j) :
    ∀ i j : Fin K, i < j → c * w i < w j := by
  have hstep (i j : Fin K) (hij : i.val + 1 = j.val) : c * w i < w j := by
    have hcw : 0 < c * w i := mul_pos (by linarith) (hp i)
    linarith [hs i j hij]
  cases K with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have hm : Monotone w := Fin.monotone_iff_le_succ.mpr (fun i => by
      have hwi : w i.castSucc ≤ c * w i.castSucc := by nlinarith [hp i.castSucc]
      exact hwi.trans (hstep i.castSucc i.succ rfl).le)
    intro i j hij
    let l : Fin (n + 1) := ⟨i.val + 1, by have hj := j.isLt; change i.val < j.val at hij; omega⟩
    exact (hstep i l rfl).trans_le (hm (by change i.val + 1 ≤ j.val; exact hij))
set_option maxHeartbeats 2400000 in
theorem tuple_squarefree (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ Cflat cY L : ℝ) (X : Data) (hX : X.K = K0) (k : Kern)
    (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hc : 2 ≤ c) (hC : 0 < Cflat)
    (hL : 1 < L) (a : Tup X) : Squarefree (aval a) := by
  have hw (i : Fin X.K) : 0 < X.w i :=
    (mul_pos hC (Real.log_pos hL)).trans_le (hb.2.2.1 i)
  have hsep := spaced_separation X.K X.w c (by linarith) hw hb.2.1
  have hmem (i : Fin X.K) :
      (a i).val ∈ (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
    rw [← hb.1 i]
    exact (Finset.mem_filter.mp (a i).property).1
  have hu (i : Fin X.K) : ((a i).val : ℝ) ≤ Real.exp (c * X.w i) :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hmem i)).1))
  have hl (i : Fin X.K) : Real.exp (X.w i) < ((a i).val : ℝ) :=
    (Finset.mem_filter.mp (hmem i)).2.2
  have hd (i j : Fin X.K) (hij : i ≠ j) : (a i).val ≠ (a j).val := by
    intro he
    have he' : ((a i).val : ℝ) = (a j).val := by exact_mod_cast he
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hexp := Real.exp_lt_exp.mpr (hsep i j hij)
      linarith [hu i, hl j]
    · have hexp := Real.exp_lt_exp.mpr (hsep j i hji)
      linarith [hu j, hl i]
  have hp (i : Fin X.K) : (a i).val.Prime := (Finset.mem_filter.mp (a i).property).2
  change Squarefree (∏ i : Fin X.K, (a i).val)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    change IsRelPrime (a i).val (a j).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hd i j hij)
  · intro i _
    exact (hp i).squarefree
set_option maxHeartbeats 2400000 in
theorem tuple_coprime (X : Data) (q : ℕ) (hq : 1 ≤ q)
    (hlarge : ∀ i : Fin X.K, ∀ p ∈ P X i, q < p) (a : Tup X) :
    Nat.Coprime (aval a) q := by
  change Nat.Coprime (∏ i : Fin X.K, (a i).val) q
  apply Nat.Coprime.prod_left
  intro i _
  apply (Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.mp (a i).property).2).mpr
  exact Nat.not_dvd_of_pos_of_lt (by omega) (hlarge i (a i).val (a i).property)
set_option maxHeartbeats 2400000 in
theorem sifted_coprime (q : ℕ) (hq : 1 ≤ q) (Z : ℝ) (hqZ : (q : ℝ) ≤ Z)
    (n : ℤ) (hn : 0 ≤ n)
    (hs : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ n) :
    Nat.Coprime n.toNat q := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpq hpn
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) hpq
  have hpZ : (p : ℝ) ≤ Z := hpqR.trans hqZ
  apply hs p hp hpZ
  have hcast : (p : ℤ) ∣ (n.toNat : ℤ) := by exact_mod_cast hpn
  simpa only [Int.toNat_of_nonneg hn] using hcast
end ArcPointGate839.Units
end
section
namespace ArcPointGate839.Certificate
set_option maxHeartbeats 2400000 in
theorem exponent_certificate (A0 E : Real) :
    10 * (A0 + 1) - (E + 13 * A0 + 10) = -(E + 3 * A0) := by ring
end ArcPointGate839.Certificate
end
section
namespace ArcPointGate839.Sum
open ArcsFold.ArcsMJ Complex
set_option maxHeartbeats 2400000 in
theorem finite_mass (h : S0Split) (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2 := by
  obtain ⟨_, _, _, hfinite, hfour, hq2⟩ := h q hq
  exact ((hfinite B).trans hfour).trans hq2
set_option maxHeartbeats 2400000 in
theorem weighted_sum {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D E : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hE : (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ E, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ H / Real.sqrt ((d : ℝ) * e)) :
    ‖∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ ≤ H * (q : ℝ)^10 := by
  have hw (d : ℕ) : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hz (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) (i : ι) (hi : i ∈ S d e) :
      ‖c d e i * Z d e i‖ ≤ H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ = ‖c d e i‖ * ‖Z d e i‖ := norm_mul _ _
      _ ≤ 1 * (H / Real.sqrt ((d : ℝ) * e)) :=
        mul_le_mul (hc d hd e he i hi) (hZ d hd e he i hi) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), div_eq_mul_inv, mul_inv_rev]; ring
  have hin (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) :
      ‖∑ i ∈ S d e, c d e i * Z d e i‖ ≤
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ ≤ ∑ i ∈ S d e, ‖c d e i * Z d e i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S d e, H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun i hi => hz d e hd he i hi)
      _ = ((S d e).card : ℝ) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) := by simp
      _ ≤ ((q : ℝ)^6) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd e he)
          (mul_nonneg (mul_nonneg hH (hw d)) (hw e))
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ D, ‖∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ E, ‖∑ i ∈ S d e, c d e i * Z d e i‖ :=
      Finset.sum_le_sum (fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ E,
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
      Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => hin d e hd he))
    _ = (q : ℝ)^6 * H * (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) *
        (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ (q : ℝ)^6 * H * (q : ℝ)^2 * (q : ℝ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) hH)) hE
        (Finset.sum_nonneg (fun e _ => hw e)) (by positivity)
    _ = H * (q : ℝ)^10 := by ring
set_option maxHeartbeats 2400000 in
theorem exponent_budget (L A0 E : ℝ) (hL : 0 < L) :
    (L ^ (A0 + 1)) ^ (10 : ℕ) * L ^ (-(E + 13 * A0 + 10)) =
      L ^ (-(E + 3 * A0)) := by
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  congr 1
  convert! ArcPointGate839.Certificate.exponent_certificate A0 E using 1 <;> ring
set_option maxHeartbeats 2400000 in
theorem q_budget (L A0 E : ℝ) (q : ℕ) (hL : 0 < L)
    (hq : (q : ℝ) ≤ L ^ (A0 + 1)) :
    (q : ℝ)^10 * L ^ (-(E + 13 * A0 + 10)) ≤ L ^ (-(E + 3 * A0)) := by
  calc
    _ ≤ (L ^ (A0 + 1))^10 * L ^ (-(E + 13 * A0 + 10)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 10) (by positivity)
    _ = _ := exponent_budget L A0 E hL
end ArcPointGate839.Sum
end
section
namespace ArcPointGate839.Normalize
open Complex
set_option maxHeartbeats 2400000 in
theorem prefactor_cancel {ι : Type*} [Fintype ι] (V : ι → ℝ) (Y M N : ℝ)
    (hV : ∀ i, 0 < V i) (hM : M ≠ 0) (hN : N ≠ 0) :
    ((∏ i, V i ^ 2 : ℝ) : ℂ)⁻¹ *
      (((∏ i, V i : ℝ) : ℂ)^2 * ((Y * M * N : ℝ) : ℂ)^2 * ((M * N : ℝ) : ℂ)⁻¹) =
        ((Y^2 * M * N : ℝ) : ℂ) := by
  have hP : (∏ i, V i : ℝ) ≠ 0 := (Finset.prod_pos (fun i _ => hV i)).ne'
  have hPc : ((∏ i, V i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [Finset.prod_pow]
  push_cast at hPc ⊢
  field_simp [hPc, hMc, hNc]
  <;> ring
set_option maxHeartbeats 2400000 in
theorem assembled_bound {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D Eset : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (L A0 E Y M N K CF : ℝ) (g : ℂ)
    (hL : 0 < L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K) (hCF : 0 ≤ CF)
    (hq : (q : ℝ) ≤ L^(A0+1))
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hEset : (∑ e ∈ Eset, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ Eset, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ K * CF * L^(-(E + 13*A0 + 10)) / Real.sqrt ((d : ℝ) * e))
    (hg : g = ((Y^2 * M * N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ e ∈ Eset, ∑ i ∈ S d e, c d e i * Z d e i) :
    ‖g‖ ≤ (K * CF) * (Y^2 * M * N) * L^(-(E + 3*A0)) := by
  have hYMN : 0 ≤ Y^2 * M * N := mul_nonneg (mul_nonneg (sq_nonneg Y) hM) hN
  rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hYMN]
  have hsum := ArcPointGate839.Sum.weighted_sum q D Eset S c Z
    (K * CF * L^(-(E + 13*A0 + 10))) (by positivity) hD hEset hcard hc hZ
  calc
    _ ≤ (Y^2 * M * N) * ((K * CF * L^(-(E + 13*A0 + 10))) * (q : ℝ)^10) :=
      mul_le_mul_of_nonneg_left hsum hYMN
    _ = (K * CF) * (Y^2 * M * N) * ((q : ℝ)^10 * L^(-(E + 13*A0 + 10))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ArcPointGate839.Sum.q_budget L A0 E q hL hq) (by positivity)
end ArcPointGate839.Normalize
end
section
namespace ArcPointGate839.Fit
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem psi_rescale (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ψ (-u / (ν : ℝ))) ∧
      HasCompactSupport (fun u => ψ (-u / (ν : ℝ))) := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun u => -u / (ν : ℝ)
      invFun := fun u => -(ν : ℝ) * u
      left_inv := by intro u; field_simp
      right_inv := by intro u; field_simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  constructor
  · exact hs.comp (contDiff_id.neg.div_const _)
  · exact hc.comp_homeomorph e
set_option maxHeartbeats 2400000 in
theorem twist_bounds (q : ℕ) [NeZero q] (χa χb : DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) :
    (∀ p : ℕ, ‖(starRingEnd ℂ) (ξ p) * χb (p : ZMod q)‖ ≤ 1) ∧
    (∀ p : ℕ, ‖ξ p * χa (p : ZMod q)‖ ≤ 1) := by
  constructor
  · intro p
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hξ p) (χb.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro p
    rw [norm_mul]
    exact (mul_le_mul (hξ p) (χa.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
set_option maxHeartbeats 2400000 in
theorem beta_conj (N B : ℝ) (β : ℤ → ℂ)
    (hs : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hb : ∀ n : ℤ, ‖β n‖ ≤ B) :
    (∀ n : ℤ, (starRingEnd ℂ) (β n) ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) ∧
    (∀ n : ℤ, ‖(starRingEnd ℂ) (β n)‖ ≤ B) := by
  exact ⟨fun n hn => hs n (by simpa using hn), fun n => by simpa using hb n⟩
set_option maxHeartbeats 2400000 in
theorem fit_at_psi_rescale (hf : ArcIntFit) (ψ : ℝ → ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (Bd : ℝ) (hBd : 0 < Bd) (j : ℕ) :
    ∃ CF x0 : ℝ, 0 < CF ∧ ∀ x M N lam : ℝ, x0 ≤ x →
      x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → |lam| ≤ Real.log x ^ Bd →
      1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧
      ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
        (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) *
          (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
        Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
        ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
            (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
          (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
              Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
            ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
              F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  exact hf _ (psi_rescale ψ ν hν hs hc).1 (psi_rescale ψ ν hν hs hc).2 Bd hBd j
end ArcPointGate839.Fit
end
section
namespace ArcPointGate839.Analytic
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem analytic_inputs (hi : ArcIntBody) (hf : ArcIntFit) (hac : AdmConj)
    (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0)
    (hηs : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hκθ : 2 * θ + 3 * κ < 1)
    (hA0 : 1 ≤ A0) (hC : 0 ≤ C) (hE : 0 < E)
    (hcY : 0 < cY) (hcX : 0 < cX) (hv0 : 0 < v0) :
    ∃ (j : ℕ) (Cflat0 : ℝ), A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ K CF x0 : ℝ, 0 < K ∧ 0 < CF ∧ Real.exp 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = K0) (k : Kern)
        (M N lam : ℝ) (q : ℕ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        1 ≤ q → (q : ℝ) ≤ |(ν : ℝ)| * Real.log x ^ A0 →
        |lam| ≤ 2 * Real.log x ^ A0 → |(ν : ℝ) * lam| ≤ 2 * Real.log x ^ A0 →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ)) *
            (1 + |s| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) ∧
          ∀ (d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q),
            1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
            1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
            ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
              Qp X k.Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
                M N q d χm χk α β t *
              Qp X k.Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
                M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
                  (fun n => (starRingEnd ℂ) (β n)) (s - t) *
              ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
              K * CF * Real.log x ^ (-(E + 13 * A0 + 10)) / Real.sqrt ((d : ℝ) * d') := by
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hBd : 0 < A0 + 1 := by linarith
  have hA : 0 < E + 13 * A0 + 10 := by linarith
  obtain ⟨j, CI, hI⟩ := hi K0 hK0 c κ θ (A0 + 1) (A0 + 1) C
    (E + 13 * A0 + 10) cY cX v0 η0 hη hηs hc hκ hκ1 hθ hθ1 hBd hBd hC hA hcY hcX hv0
  refine ⟨j, max CI (A0 + 2), le_max_right _ _, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨KI, xI, hKI⟩ := hI Cflat ((le_max_left _ _).trans hCf)
  obtain ⟨CF, xF, hCF, hF⟩ := ArcPointGate839.Fit.fit_at_psi_rescale hf ψ ν hν hψ hψc (A0 + 1) hBd j
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ hκ1 ν
  let xp := max xI (max xF xS)
  refine ⟨max KI 1, CF, xp, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hCF,
    hxS.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro x hx X hX k M N lam q ξ α β hRoot hv hM hN hMN hq hqν hlam hμ hξ hα hβ hβB
  have hxI : xI ≤ x := (le_max_left _ _).trans hx
  have hxF : xF ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxS' : xS ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    (hS x hxS').1 (hS x hxS').2.1 ((le_max_right _ _).trans hCf) hqν hlam hμ
  obtain ⟨_, hMNpos, F, hFc, hFd, hFi, hFinv⟩ := hF x M N lam hxF hM hN hscale.2.1
  refine ⟨F, hFc, hFd, hFi, hFinv, ?_⟩
  intro d d' χa χb χm χk χr χs hd hdp hd' hdp'
  letI : NeZero q := ⟨by omega⟩
  have hb := ArcPointGate839.Fit.beta_conj N (Real.log x ^ C) β hβ hβB
  have hMp : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    exact hexp.trans_le (hxS.trans hxS')) _) hM
  have hIbound := hKI x hxI X hX k M N ((ν : ℝ) * lam) (-(ν : ℝ) * lam) CF q d d'
    χm χk χr χs (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) α β (fun m => (starRingEnd ℂ) (α m))
    (fun n => (starRingEnd ℂ) (β n)) F hRoot.1 hRoot.2.1 hv hq hscale.1
    hd hdp hd' hdp' hM hN hMN hscale.2.2.1 hscale.2.2.2.1
    (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).1 (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).2
    hα (hac x κ M α hMp hα) hβ hβB hb.1 hb.2 hFc hFd
  exact hIbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left KI 1) hCF.le)
      (Real.rpow_nonneg (by linarith [(hS x hxS').1]) _)) (Real.sqrt_nonneg _))
end ArcPointGate839.Analytic
end
section
namespace ArcPointGate839.Reduction
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory
noncomputable section
def G (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℝ → ℂ :=
fun θ =>
                ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
                  ∑ a : Tup X, ∑ b : Tup X,
                    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
                      ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
                      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                          let t : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s
                          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                            (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                            Complex.exp (2 * Real.pi * I * (θ : ℂ) *
                              ((t - ν * ((aval a : ℤ) - aval b) : ℤ) : ℂ))
def sixTerm (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η0 ((aval a : ℝ) / Y) * η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        (χ 0) (aval a : ZMod q) * (χ 1) (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                (χ 2) ((m.toNat / d : ℕ) : ZMod q) * (χ 3) (kk : ZMod q) *
                (χ 4) ((r.toNat / d' : ℕ) : ZMod q) * (χ 5) (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0
def Reconstruction : Prop :=
  ∀ (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam θ : ℝ)
    (q : ℕ) (h' : ℤ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    0 < Y → 0 < M → 0 < N → ν ≠ 0 → 1 ≤ q →
    θ = (h' : ℝ) / q + lam / Y →
    (∀ a : Tup X, Nat.Coprime (aval a) q) →
    (∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q) →
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d d', (S d d').card ≤ q^6) ∧ (∀ d d', ∀ χ ∈ S d d', ‖c d d' χ‖ ≤ 1) ∧
      G X Y M N η0 ψ ν ξ α β θ =
        ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ d ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ d' ∈ ArcPointGate839.Split.parts q ⌊2*M⌋₊,
        ∑ χ ∈ S d d', c d d' χ * sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β
def H (X : Data) (Y M N : ℝ) (η0 : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  F (t / (M * N)) s *
    Qp X Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χ 1 (p : ZMod q))
      M N q d (χ 2) (χ 3) α β t *
    Qp X Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χ 0 (p : ZMod q))
      M N q d' (χ 4) (χ 5) (fun m => (starRingEnd ℂ) (α m))
        (fun n => (starRingEnd ℂ) (β n)) (s - t) *
    ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
set_option maxHeartbeats 2400000 in
theorem sixTerm_kernel (hks : KernelSum)
    (X : Data) (Y M N : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (q d d' : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (F : ℝ → ℝ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N) (hν : ν ≠ 0) (hq : 1 ≤ q)
    (hd : 1 ≤ d) (hdp : ∀ p ∈ d.primeFactors, p ∣ q)
    (hd' : 1 ≤ d') (hdp' : ∀ p ∈ d'.primeFactors, p ∣ q)
    (hV : ∀ i : Fin X.K, 0 < Vb X i) (hsq : ∀ a : Tup X, Squarefree (aval a))
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hFi : Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1))
    (hInv : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
        ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
          F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
            (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H0 := H X Y M N η0 ν lam q d d' χ ξ α β F
    Integrable (fun p : ℝ × ℝ => H0 p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H0 s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H0 s t) ∧
      sixTerm X Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H0 s t := by
  exact (hks X Y M N η0 ψ ν lam q d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    ξ α β F hY hM hN hν hq hd hdp hd' hdp' hV hsq hη hα hβ hFi hInv).2.2
end
end ArcPointGate839.Reduction
end
section
namespace ArcPointGate839.Char
open scoped BigOperators
noncomputable section
variable (q : ℕ) [NeZero q]
abbrev U := (ZMod q)ˣ
abbrev V := Fin 6 → U q
abbrev D := Fin 6 → DirichletCharacter ℂ q
def integerPhase (h' ν : ℤ) (s0 s0' : ℕ) (z : Fin 6 → ℤ) : ℤ :=
  h' * (z 1 * s0 * z 2 * z 3 - z 0 * s0' * z 4 * z 5 - ν * (z 0 - z 1))
def phasePoly (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ZMod q :=
  (h' : ZMod q) * ((u 1 : ZMod q) * s0 * (u 2 : ZMod q) * (u 3 : ZMod q) -
    (u 0 : ZMod q) * s0' * (u 4 : ZMod q) * (u 5 : ZMod q) -
    (ν : ZMod q) * ((u 0 : ZMod q) - (u 1 : ZMod q)))
def phase (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ℂ :=
  ZMod.stdAddChar (phasePoly q h' ν s0 s0' u)
set_option maxHeartbeats 2400000 in
theorem phase_norm (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) :
    ‖phase q h' ν s0 s0' u‖ = 1 := by
  exact AddChar.norm_apply _ _
set_option maxHeartbeats 2400000 in
theorem phase_lift (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) (z : Fin 6 → ℤ)
    (hz : ∀ i, (z i : ZMod q) = (u i : ZMod q)) :
    phase q h' ν s0 s0' u =
      Complex.exp (2 * Real.pi * Complex.I * (integerPhase h' ν s0 s0' z : ℂ) / (q : ℂ)) := by
  have hpoly : phasePoly q h' ν s0 s0' u = (integerPhase h' ν s0 s0' z : ZMod q) := by
    simp only [phasePoly, integerPhase, Int.cast_mul, Int.cast_sub, Int.cast_natCast, hz]
  rw [phase, hpoly, ZMod.stdAddChar_coe]
end
end ArcPointGate839.Char
end
section
namespace ArcPointGate839.Phase
open Complex ArcsFold.ArcsMJ
set_option maxHeartbeats 2400000 in
theorem phase_expansion (hce : CharExpand) (q : ℕ) (hq : 1 ≤ q)
    (h' ν : ℤ) (d d' : ℕ) :
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q^6 ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ z : Fin 6 → ℤ, (∀ i, IsUnit (z i : ZMod q)) →
        Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
          ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (z i : ZMod q) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨S, c, hcard, hc, hexp⟩ := hce q hq (ArcPointGate839.Char.phase q h' ν d d')
    (fun u => (ArcPointGate839.Char.phase_norm q h' ν d d' u).le)
  refine ⟨S, c, hcard, hc, fun z hz => ?_⟩
  let u : Fin 6 → (ZMod q)ˣ := fun i => (hz i).unit
  have hu (i : Fin 6) : (z i : ZMod q) = (u i : ZMod q) := (hz i).unit_spec.symm
  have hp := ArcPointGate839.Char.phase_lift q h' ν d d' u z hu
  have hcast : Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
      Complex.exp (2 * Real.pi * I * (ArcPointGate839.Char.integerPhase h' ν d d' z : ℂ) / (q : ℂ)) := by
    congr 1
    unfold ArcPointGate839.Char.integerPhase
    push_cast
    ring
  rw [hcast, ← hp, hexp u]
  simp only [hu]
set_option maxHeartbeats 2400000 in
theorem prod_six (q : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) (z : Fin 6 → ℤ) :
    (∏ i : Fin 6, χ i (z i : ZMod q)) =
      χ 0 (z 0 : ZMod q) * χ 1 (z 1 : ZMod q) * χ 2 (z 2 : ZMod q) *
      χ 3 (z 3 : ZMod q) * χ 4 (z 4 : ZMod q) * χ 5 (z 5 : ZMod q) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  norm_num
  <;> ring
  rfl
end ArcPointGate839.Phase
end
section
namespace ArcPointGate839.Finite
open ArcsFold.ArcsMJ Complex
noncomputable section
set_option maxHeartbeats 2400000 in
theorem sum_exchange {ι κ : Type*} (I : Finset ι) (D E : Finset ℕ)
    (S : ℕ → ℕ → Finset κ) (f : ℕ → ℕ → κ → ι → ℂ) :
    (∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, ∑ i ∈ I, f d e χ i) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ I, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))
    _ = ∑ d ∈ D, ∑ i ∈ I, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm
set_option maxHeartbeats 2400000 in
theorem reconstruct_finite (hce : CharExpand) (hsplit : S0Split)
    {ι : Type*} (I : Finset ι) (q B : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (n r : ι → ℕ) (z : ℕ → ℕ → ι → Fin 6 → ℤ) (W : ι → ℂ)
    (hn : ∀ i ∈ I, 1 ≤ n i ∧ n i ≤ B) (hr : ∀ i ∈ I, 1 ≤ r i ∧ r i ≤ B)
    (hu : ∀ i ∈ I, W i ≠ 0 → ∀ j : Fin 6,
      IsUnit (z (s0Part q (n i)) (s0Part q (r i)) i j : ZMod q)) :
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d e, (S d e).card ≤ q^6) ∧ (∀ d e, ∀ χ ∈ S d e, ‖c d e χ‖ ≤ 1) ∧
      (∑ i ∈ I, W i *
        Complex.exp (2 * Real.pi * Complex.I *
          (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n i)) (s0Part q (r i))
            (z (s0Part q (n i)) (s0Part q (r i)) i) : ℤ) : ℝ) / q : ℝ))) =
        ∑ d ∈ ArcPointGate839.Split.parts q B, ∑ e ∈ ArcPointGate839.Split.parts q B,
        ∑ χ ∈ S d e, c d e χ *
          ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧
              (e ∣ r i ∧ Nat.Coprime (r i / e) q) then
            W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0 := by
  classical
  choose S c hcard hc he using fun d e => ArcPointGate839.Phase.phase_expansion hce q hq h' ν d e
  refine ⟨S, c, hcard, hc, ?_⟩
  let D := ArcPointGate839.Split.parts q B
  have hinner (i : ι) (d e : ℕ) :
      (∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0)) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · by_cases he : e ∣ r i ∧ Nat.Coprime (r i / e) q
      · have hde : (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q) := ⟨hd, he⟩
        simp only [if_pos hd, if_pos he, if_pos hde, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => he h.2
        simp only [if_neg hde, mul_zero, Finset.sum_const_zero, if_pos hd, if_neg he]
    · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => hd h.1
      simp only [if_neg hde, mul_zero, Finset.sum_const_zero, if_neg hd]
  rw [show (∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
      ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
        then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) from by
    simp only [Finset.mul_sum]
    exact sum_exchange I D D S _]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  simp_rw [hinner]
  have heCollapse (d : ℕ) :
      (∑ e ∈ D, if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        W i * ∑ χ ∈ S d (s0Part q (r i)), c d (s0Part q (r i)) χ *
          ∏ j : Fin 6, χ j (z d (s0Part q (r i)) i j : ZMod q) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · simp only [if_pos hd]
      exact ArcPointGate839.Split.split_filter hsplit q B (r i) hq (hr i hi).1 (hr i hi).2 _
    · simp only [if_neg hd, Finset.sum_const_zero]
  simp_rw [heCollapse]
  rw [ArcPointGate839.Split.split_filter hsplit q B (n i) hq (hn i hi).1 (hn i hi).2]
  by_cases hW : W i = 0
  · simp [hW]
  · exact congrArg (fun v : ℂ => W i * v)
      (he (s0Part q (n i)) (s0Part q (r i)) (z (s0Part q (n i)) (s0Part q (r i)) i) (hu i hi hW)).symm
end
end ArcPointGate839.Finite
end
section
namespace ArcPointGate839.Reconstruct
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction
noncomputable section
abbrev Ix (X : Data) := Tup X × Tup X × ℤ × ℤ × ℤ × ℤ
def range6 (X : Data) (M N : ℝ) : Finset (Ix X) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ
    (Finset.Icc (1 : ℤ) ⌊2*N⌋ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2*N⌋))))
def coord {X : Data} (d e : ℕ) (j : Ix X) : Fin 6 → ℤ :=
  ![(aval j.1 : ℤ), (aval j.2.1 : ℤ), ((j.2.2.1.toNat / d : ℕ) : ℤ),
    j.2.2.2.1, ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ), j.2.2.2.2.2]
set_option maxHeartbeats 2400000 in
theorem coord0 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 0 = (aval j.1 : ℤ) := rfl
set_option maxHeartbeats 2400000 in
theorem coord1 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 1 = (aval j.2.1 : ℤ) := rfl
set_option maxHeartbeats 2400000 in
theorem coord2 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 2 = ((j.2.2.1.toNat / d : ℕ) : ℤ) := rfl
set_option maxHeartbeats 2400000 in
theorem coord3 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 3 = j.2.2.2.1 := rfl
set_option maxHeartbeats 2400000 in
theorem coord4 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 4 = ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ) := rfl
set_option maxHeartbeats 2400000 in
theorem coord5 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 5 = j.2.2.2.2.2 := rfl
def weight {X : Data} (Y : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (j : Ix X) : ℂ :=
  let a := aval j.1
  let b := aval j.2.1
  let m := j.2.2.1
  let kk := j.2.2.2.1
  let r := j.2.2.2.2.1
  let ss := j.2.2.2.2.2
  let t : ℤ := (b : ℤ)*m*kk - (a : ℤ)*r*ss
  sig ξ a * (starRingEnd ℂ) (sig ξ b) *
    ((η0 ((a : ℝ) / Y) * η0 ((b : ℝ) / Y) : ℝ) : ℂ) *
    (α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
      (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))
set_option maxHeartbeats 2400000 in
theorem phase_param (Y lam θ : ℝ) (q : ℕ) (h' ν : ℤ)
    (hθ : θ = (h' : ℝ) / q + lam / Y) (t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν*(a-b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [hθ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem polynomial (hsplit : S0Split) (q : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (X : Data) (j : Ix X) (hm : 1 ≤ j.2.2.1) (hr : 1 ≤ j.2.2.2.2.1) :
    ArcPointGate839.Char.integerPhase h' ν (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat)
      (coord (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat) j) =
      h' * ((aval j.2.1 : ℤ) * j.2.2.1 * j.2.2.2.1 -
        (aval j.1 : ℤ) * j.2.2.2.2.1 * j.2.2.2.2.2 - ν * ((aval j.1 : ℤ) - aval j.2.1)) := by
  have hdm : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = j.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.1)] using hc
  have hdr : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = j.2.2.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.2.2.1)] using hc
  change h' * ((aval j.2.1 : ℤ) * (s0Part q j.2.2.1.toNat : ℤ) *
    ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.1 -
    (aval j.1 : ℤ) * (s0Part q j.2.2.2.2.1.toNat : ℤ) *
    ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.2.2 -
    ν * ((aval j.1 : ℤ) - aval j.2.1)) = _
  calc
    _ = h' * ((aval j.2.1 : ℤ) *
        ((s0Part q j.2.2.1.toNat : ℤ) * ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.1 -
        (aval j.1 : ℤ) * ((s0Part q j.2.2.2.2.1.toNat : ℤ) *
          ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.2.2 -
        ν * ((aval j.1 : ℤ) - aval j.2.1)) := by ring
    _ = _ := by rw [hdm, hdr]
set_option maxHeartbeats 2400000 in
theorem reconstruction (hsplit : S0Split) (hce : CharExpand) : Reconstruction := by
  classical
  intro X Y M N η0 ψ ν lam θ q h' ξ α β hY hM hN hν hq hθ htuple hβunit
  let J := range6 X M N
  let n : Ix X → ℕ := fun j => j.2.2.1.toNat
  let r : Ix X → ℕ := fun j => j.2.2.2.2.1.toNat
  let W : Ix X → ℂ := weight Y η0 ψ ν lam ξ α β
  have hmem (j : Ix X) (hj : j ∈ J) :
      j.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
      j.2.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.2.2 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ := by
    simpa only [J, range6, Finset.mem_product, Finset.mem_univ, true_and] using hj
  have hn (j : Ix X) (hj : j ∈ J) : 1 ≤ n j ∧ n j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).1
  have hr (j : Ix X) (hj : j ∈ J) : 1 ≤ r j ∧ r j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).2.2.1
  have hu (j : Ix X) (hj : j ∈ J) (hW : W j ≠ 0) (l : Fin 6) :
      IsUnit (coord (s0Part q (n j)) (s0Part q (r j)) j l : ZMod q) := by
    have hβk : β j.2.2.2.1 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hβs : β j.2.2.2.2.2 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hku : IsUnit (j.2.2.2.1 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβk).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβk).2
    have hsu : IsUnit (j.2.2.2.2.2 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβs).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβs).2
    have hmcu := ((hsplit q hq).1 (n j) (hn j hj).1).2.2.2.1
    have hrcu := ((hsplit q hq).1 (r j) (hr j hj).1).2.2.2.1
    fin_cases l
    · change IsUnit (((aval j.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.1)
    · change IsUnit (((aval j.2.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.2.1)
    · change IsUnit (((n j / s0Part q (n j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hmcu
    · change IsUnit (j.2.2.2.1 : ZMod q)
      exact hku
    · change IsUnit (((r j / s0Part q (r j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hrcu
    · change IsUnit (j.2.2.2.2.2 : ZMod q)
      exact hsu
  obtain ⟨S, c, hcard, hc, hsum⟩ := ArcPointGate839.Finite.reconstruct_finite hce hsplit J q ⌊2*M⌋₊ hq h' ν
    n r coord W hn hr hu
  refine ⟨S, c, hcard, hc, ?_⟩
  have hflat : G X Y M N η0 ψ ν ξ α β θ =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ J, W j * Complex.exp (2 * Real.pi * I *
        (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n j)) (s0Part q (r j))
          (coord (s0Part q (n j)) (s0Part q (r j)) j) : ℤ) : ℝ) / q : ℝ)) := by
    unfold G
    congr 1
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [polynomial hsplit q hq h' ν X (a,b,m,kk,rr,ss)
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hrr).1]
    rw [phase_param Y lam θ q h' ν hθ]
    push_cast
    ring
  have hterm (d e : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X Y M N η0 ψ ν lam q d e χ ξ α β =
        ∑ j ∈ J, if (d ∣ n j ∧ Nat.Coprime (n j / d) q) ∧
            (e ∣ r j ∧ Nat.Coprime (r j / e) q) then
          W j * ∏ l : Fin 6, χ l (coord d e j l : ZMod q) else 0 := by
    unfold sixTerm
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [ArcPointGate839.Phase.prod_six]
    by_cases hc : d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q ∧ e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q
    · have hc' : (d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q) := by tauto
      rw [if_pos hc, if_pos hc']
      simp only [coord0, coord1, coord2, coord3, coord4, coord5, Int.cast_natCast]
      push_cast
      ring
    · have hc' : ¬ ((d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q)) := by tauto
      rw [if_neg hc, if_neg hc']
      ring
  rw [hflat, hsum]
  simp_rw [← hterm]
end
end ArcPointGate839.Reconstruct
end
section
namespace ArcPointGate839.Root
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction
set_option maxHeartbeats 2400000 in
theorem arcPoint_from_reconstruction (hr : Reconstruction) (hp : ArcParam)
    (hsplit : S0Split) (had : AdmConj) (has : AdmSupport) (hks : KernelSum)
    (hf : ArcIntFit) (hi : ArcIntBody) : ArcPointBody := by
  classical
  intro K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc
    hc hκ hθ hκθ hA0 hC hE hcY hcθ hcX hv0
  obtain ⟨j, Cflat0, hflat, hAC⟩ := ArcPointGate839.Analytic.analytic_inputs hi hf had
    K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc hc hκ hθ hκθ hA0 hC hE hcY hcX hv0
  refine ⟨Cflat0, hflat, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨K, CF, xI, hK, hCF, hxI, hA⟩ := hAC Cflat hCf ν hν
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ (by linarith) ν
  refine ⟨K * CF, max xI xS, mul_pos hK hCF, hxI.trans (le_max_left _ _), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hηeq hV hM hN hMN hξ hα hβs hβB
  have hxi : xI ≤ x := (le_max_left _ _).trans hx
  have hxs : xS ≤ x := (le_max_right _ _).trans hx
  have hL : 2 ≤ Real.log x := (hS x hxs).1
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hxS.trans hxs)
  have hMp : 0 < M := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hN
  have hY : 0 < k.Y := lt_of_lt_of_le zero_lt_one hRoot.1.2.2.2.2.1
  have hψeq : k.ψ1 = ψ := hRoot.2.2.2.2.2.2
  change ∀ θ0 ∈ ArcsFold.Engine.M1nu (Real.log x) A0 k.Y ν,
    ‖G X k.Y M N k.η k.ψ1 ν ξ α β θ0‖ ≤
      (K * CF) * (k.Y ^ 2 * M * N) * Real.log x ^ (-(E + 3 * A0))
  rw [hηeq, hψeq]
  intro θ0 hθ0
  obtain ⟨kk, h, n, q, h', lam, hkk, hkkbd, hgcd, hdelta, hqeq, hq, hqbd,
    hθeq, hlam, hlam2, hμ, hphase⟩ := hp (Real.log x) A0 k.Y ν
      (by linarith) (by linarith) hY hν θ0 hθ0
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    hL (hS x hxs).2.1 (hflat.trans hCf) hqbd hlam2 hμ
  have hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N :=
    fun n hn => ⟨(hβs n hn).1, (hβs n hn).2.1⟩
  have htuple : ∀ a : Tup X, Nat.Coprime (aval a) q := by
    intro a
    apply ArcPointGate839.Units.tuple_coprime X q hq
    intro i p hp
    exact_mod_cast ArcPointGate839.Threshold.band_prime_above_q K0 hK0 c κ Cflat cY
      (Real.log x) X hX k hRoot.1 (by linarith) q hscale.2.2.2.2 i p hp
  have hβunit : ∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q := by
    intro n hn
    have hn0 : 0 ≤ n := by
      have hreal : (0 : ℝ) ≤ n := (hNp.trans (hβ n hn).1).le
      exact_mod_cast hreal
    refine ⟨hn0, ArcPointGate839.Units.sifted_coprime q hq _
      (hscale.1.trans (hS x hxs).2.2) n hn0 ?_⟩
    exact (hβs n hn).2.2
  obtain ⟨S, coeff, hcard, hcoeff, hG⟩ := hr X k.Y M N η0 ψ ν lam θ0 q h' ξ α β
    hY hMp hNp hν hq hθeq htuple hβunit
  obtain ⟨F, hFc, hFd, hFi, hFinv, hIb⟩ := hA x hxi X hX k M N lam q ξ α β hRoot hV
    hM hN hMN hq hqbd hlam2 hμ hξ hα hβ hβB
  let D := ArcPointGate839.Split.parts q ⌊2 * M⌋₊
  let Z : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ :=
    fun d d' χ => ∫ s : ℝ, ∫ t : ℝ, H X k.Y M N η0 ν lam q d d' χ ξ α β F s t
  have hvpos : ∀ i : Fin X.K, 0 < Vb X i := fun i => hv0.trans_le (hV i)
  have hsq : ∀ a : Tup X, Squarefree (aval a) := fun a =>
    ArcPointGate839.Units.tuple_squarefree K0 hK0 c κ Cflat cY (Real.log x) X hX k
      hRoot.1 hc (by linarith [hflat, hCf]) (by linarith) a
  have hpart (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
  have hker (d : ℕ) (hd : d ∈ D) (d' : ℕ) (hd' : d' ∈ D)
      (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * Z d d' χ :=
    (sixTerm_kernel hks X k.Y M N η0 ψ ν lam q d d' χ ξ α β F hY hMp hNp hν hq
      (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2
      hvpos hsq hηs (has x κ M α hα).1 hβ hFi hFinv).2.2.2
  have hsum : (∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d',
      coeff d d' χ * sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β) =
      (((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
        ((M*N : ℝ) : ℂ)⁻¹) * ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' hd'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [hker d hd d' hd' χ]
    ring
  have hg : G X k.Y M N η0 ψ ν ξ α β θ0 = ((k.Y^2*M*N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [hG, hsum, ← mul_assoc,
      ArcPointGate839.Normalize.prefactor_cancel (fun i : Fin X.K => Vb X i) k.Y M N hvpos hMp.ne' hNp.ne']
  apply ArcPointGate839.Normalize.assembled_bound q D D S coeff Z (Real.log x) A0 E k.Y M N K CF
    (G X k.Y M N η0 ψ ν ξ α β θ0) (by linarith) hMp.le hNp.le hK.le hCF.le hscale.1
    (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq) (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq)
    (fun d _ d' _ => hcard d d') (fun d _ d' _ χ hχ => hcoeff d d' χ hχ) ?_ hg
  intro d hd d' hd' χ _
  exact hIb d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2
end ArcPointGate839.Root
end
section
namespace ArcPointGate839.ArcPoint
open ArcsFold.ArcsMJ
set_option maxHeartbeats 2400000 in
theorem arcPoint : ArcPoint := by
  intro hp hsplit hce _hSig had has hks hf hi
  exact ArcPointGate839.Root.arcPoint_from_reconstruction
    (ArcPointGate839.Reconstruct.reconstruction hsplit hce) hp hsplit had has hks hf hi
end ArcPointGate839.ArcPoint
end
section
namespace ArcsFold.Gate840A
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem fourPhase (θ : ℝ) (h' : ℤ) (q : ℕ) (lam Y : ℝ) (hθ : θ = (h' : ℝ) / q + lam / Y)
    (ν t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  subst hθ
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem arcParam_holds : ArcsFold.ArcsMJ.ArcParam := by
  intro L A0 Y ν hL hA0 hY hν θ hθ
  obtain ⟨hθ0, hθ1, hφ⟩ := hθ
  obtain ⟨-, -, kk, h, hkk1, hkkL, hgcd, hdZ⟩ := hφ
  have hkpos : (0 : ℝ) < kk := by exact_mod_cast hkk1
  have hLA : (1 : ℝ) ≤ L ^ A0 := le_trans (by exact_mod_cast hkk1) hkkL
  have hYne : Y ≠ 0 := ne_of_gt hY
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have habsν : (1 : ℝ) ≤ |(ν : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hν
  set n0 : ℤ := round (Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk) with hn0
  set n : ℤ := n0 + ⌊-(ν : ℝ) * θ⌋ with hn
  set δ : ℝ := -(ν : ℝ) * θ - (h : ℝ) / kk - n with hδdef
  have hδ : |δ| ≤ 2 * L ^ A0 / Y := by
    have e : δ = Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk - (n0 : ℝ) := by
      rw [hδdef, hn, ← Int.self_sub_floor]; push_cast; ring
    rw [e]; exact hdZ
  have hδY : |δ| * Y ≤ 2 * L ^ A0 := (le_div_iff₀ hY).mp hδ
  have hq : ((ν.natAbs * kk : ℕ) : ℝ) = |(ν : ℝ)| * kk := by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  have h6 : 1 ≤ ν.natAbs * kk := Nat.mul_pos (Int.natAbs_pos.mpr hν) hkk1
  have h7 : ((ν.natAbs * kk : ℕ) : ℝ) ≤ |(ν : ℝ)| * L ^ A0 := by
    rw [hq]; exact mul_le_mul_of_nonneg_left hkkL (abs_nonneg _)
  have h9 : |-δ * Y / ν| ≤ 2 * L ^ A0 / |(ν : ℝ)| := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hδY (abs_nonneg _)
  have h10 : |-δ * Y / ν| ≤ 2 * L ^ A0 :=
    h9.trans (div_le_self (by positivity) habsν)
  have h11 : |(ν : ℝ) * (-δ * Y / ν)| ≤ 2 * L ^ A0 := by
    rw [show (ν : ℝ) * (-δ * Y / ν) = -(δ * Y) by field_simp]
    rw [abs_neg, abs_mul, abs_of_pos hY]; exact hδY
  suffices H : ∃ h' : ℤ, θ = (h' : ℝ) / ((ν.natAbs * kk : ℕ) : ℝ) + (-δ * Y / ν) / Y by
    obtain ⟨h', h8⟩ := H
    exact ⟨kk, h, n, ν.natAbs * kk, h', -δ * Y / ν, hkk1, hkkL, hgcd, hδ, rfl, h6, h7, h8, h9,
      h10, h11, fun t a b => fourPhase θ h' _ _ Y h8 ν t a b⟩
  rcases lt_or_gt_of_ne hν with hneg | hpos
  ·
    refine ⟨h + n * kk, ?_⟩
    have hab : |(ν : ℝ)| = -(ν : ℝ) := abs_of_neg (by exact_mod_cast hneg)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring
  ·
    refine ⟨-(h + n * kk), ?_⟩
    have hab : |(ν : ℝ)| = (ν : ℝ) := abs_of_pos (by exact_mod_cast hpos)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring
end ArcsFold.Gate840A
end
section
namespace ArcsFold.Gate840Q
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem dZ_meas840 : Measurable ArcsFold.Dirty.dZ := by
  have hr : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    funext x; rw [round_eq]
  have hm : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    rw [hr]
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))
  unfold ArcsFold.Dirty.dZ
  exact (measurable_id.sub hm).abs
set_option maxHeartbeats 2400000 in
theorem M1_meas840 (L A0 Y : ℝ) : MeasurableSet (ArcsFold.Dirty.M1 L A0 Y) := by
  have e : ArcsFold.Dirty.M1 L A0 Y = Set.Ico 0 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({_θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        {θ : ℝ | ArcsFold.Dirty.dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}) := by
    ext θ
    simp only [ArcsFold.Dirty.M1, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_iUnion]
    constructor
    · rintro ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
      exact ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
    · rintro ⟨⟨h0, h1⟩, kk, h, ⟨hk1, hk2, hk3⟩, hk4⟩
      exact ⟨h0, h1, kk, h, hk1, hk2, hk3, hk4⟩
  rw [e]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    (measurableSet_le (dZ_meas840.comp (measurable_id.sub_const _)) measurable_const)
set_option maxHeartbeats 2400000 in
theorem M1nu_meas840 (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ico 0 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' ArcsFold.Dirty.M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, and_assoc]
  rw [e]
  exact measurableSet_Ico.inter
    ((measurable_fract.comp (measurable_id.const_mul (-(ν : ℝ)))) (M1_meas840 L A0 Y))
set_option maxHeartbeats 2400000 in
theorem M1nu_in_Icc840 (L A0 Y : ℝ) (ν : ℤ) : M1nu L A0 Y ν ⊆ Set.Icc 0 1 :=
  fun _ hθ => ⟨hθ.1, hθ.2.1.le⟩
set_option maxHeartbeats 2400000 in
theorem qMajIntegral_holds : ArcsFold.ArcsMJ.QMajIntegral := by
  intro X k L A0 ν M N ξ α β G
  have hSm : MeasurableSet (M1nu L A0 k.Y ν) := M1nu_meas840 L A0 k.Y ν
  have hsub := M1nu_in_Icc840 L A0 k.Y ν
  have hfin : volume (M1nu L A0 k.Y ν) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    simp [Real.volume_Icc]
  have hint : ∀ f : ℝ → ℂ, Continuous f → Integrable f (volume.restrict (M1nu L A0 k.Y ν)) :=
    fun f hf => (hf.integrableOn_Icc).mono_set hsub
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hbdd : BddAbove ((fun θ => ‖G θ‖) '' M1nu L A0 k.Y ν) :=
    (isCompact_Icc.bddAbove_image hGc.norm.continuousOn).mono (Set.image_mono hsub)
  have hEq : QMaj X k L A0 ν M N ξ α β = ∫ θ in M1nu L A0 k.Y ν, G θ := by
    simp only [G]
    unfold ArcsFold.EngineHead.QMaj ArcsFold.EngineEnd.Hnu ArcsFold.Engine.cmpNu
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro a _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro b _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum]
    swap
    · intro m _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro kk _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro r _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [integral_finsetSum]
    swap
    · intro s _; exact hint _ (by fun_prop)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [integral_const_mul]
    ring
  refine ⟨hSm, hfin, hGc, hint G hGc, hbdd, hEq, ?_, ?_⟩
  · rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin
      (fun θ hθ => le_csSup hbdd (Set.mem_image_of_mem _ hθ))
  · intro B _ hB
    rw [hEq, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hfin hB
end ArcsFold.Gate840Q
end
section
open scoped BigOperators
open MeasureTheory Complex
namespace FrozenKernel841
set_option maxHeartbeats 2400000 in
theorem scale_power (u v D s t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D) :
    ((u / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I) *
        (D : ℂ) ^ (-((s : ℂ) * I)) := by
  rw [ofReal_div, ofReal_div, div_cpow_ofReal_nonneg hu hD.le,
    div_cpow_ofReal_nonneg hv hD.le, div_mul_div_comm,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hD.ne'), cpow_neg]
  have he : (t : ℂ) * I + ((s - t : ℝ) : ℂ) * I = (s : ℂ) * I := by
    push_cast
    ring
  rw [he, div_eq_mul_inv]
set_option maxHeartbeats 2400000 in
theorem support_interval (b m k Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M)
    (hN : 0 < N) (hb : 1 ≤ b / Y ∧ b / Y ≤ 4)
    (hm : M < m ∧ m ≤ 2 * M) (hk : N < k ∧ k ≤ 2 * N) :
    1 ≤ b * m * k / (Y * (M * N)) ∧ b * m * k / (Y * (M * N)) ≤ 16 := by
  have hb1 : Y ≤ b := by simpa using (le_div_iff₀ hY).mp hb.1
  have hb4 : b ≤ 4 * Y := (div_le_iff₀ hY).mp hb.2
  have hD : 0 < Y * (M * N) := mul_pos hY (mul_pos hM hN)
  have hb0 : 0 ≤ b := le_trans hY.le hb1
  have hm0 : 0 ≤ m := le_trans hM.le hm.1.le
  have hk0 : 0 ≤ k := le_trans hN.le hk.1.le
  have hlow : Y * M * N ≤ b * m * k := by gcongr <;> linarith
  have hhigh : b * m * k ≤ (4 * Y) * (2 * M) * (2 * N) := by
    gcongr <;> linarith
  constructor
  · apply (le_div_iff₀ hD).mpr
    nlinarith [hlow]
  · apply (div_le_iff₀ hD).mpr
    nlinarith [hhigh]
set_option maxHeartbeats 2400000 in
theorem finite_exchange {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (J : ι → ℝ → ℝ → ℂ)
    (hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => J i p.1 p.2)) :
    Integrable (fun p : ℝ × ℝ => ∑ i ∈ S, c i * J i p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (fun t : ℝ => ∑ i ∈ S, c i * J i s t)) ∧
      Integrable (fun s : ℝ => ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) ∧
      (∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) =
        ∑ i ∈ S, c i * ∫ s : ℝ, ∫ t : ℝ, J i s t := by
  have hc : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) :=
    fun i hi => (hJ i hi).const_mul (c i)
  have hsum := integrable_finsetSum S hc
  refine ⟨hsum, hsum.prod_right_ae, hsum.integral_prod_left, ?_⟩
  rw [← integral_prod _ hsum]
  change (∫ p : ℝ × ℝ, ∑ i ∈ S, c i * J i p.1 p.2) = _
  rw [integral_finsetSum S hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul]
  congr 1
  exact integral_prod _ (hJ i hi)
set_option maxHeartbeats 2400000 in
theorem sum_nat_int (M : ℝ) (hM : 0 ≤ M) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (1 : ℕ) ⌊2 * M⌋₊, f n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, f m := by
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor
    · exact_mod_cast hn.1
    · rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)]
      exact_mod_cast hn.2
  · intro a ha b hb hab
    exact_mod_cast hab
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hmn : 0 ≤ m := by omega
    refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hmn⟩
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have hf := hm.2
      rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)] at hf
      omega
  · intros
    rfl
open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ
set_option maxHeartbeats 2400000 in
theorem sig_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) := by
  simp only [sig, Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
set_option maxHeartbeats 2400000 in
theorem sig_conj_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q) := by
  rw [sig_mul_char q χ _ n hn]
  simp only [sig, map_prod]
noncomputable def bCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (b : Tup X) : ℂ :=
  sig ρ (aval b) * (η ((aval b : ℝ) / Y) : ℂ) *
    Complex.exp (2 * Real.pi * I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ))
noncomputable def mCoeff (q d : ℕ) (χ : DirichletCharacter ℂ q)
    (α : ℤ → ℂ) (m : ℤ) : ℂ :=
  if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q then
    α m * χ ((m.toNat / d : ℕ) : ZMod q) else 0
set_option maxHeartbeats 2400000 in
theorem Qp_expand (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      ((((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ))⁻¹ *
        ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
          ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
              (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
                (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  have hm : ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
      (fun m : ℕ => if d ∣ m ∧ Nat.Coprime (m / d) q then α m * χm (m / d : ℕ) else 0) t =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int M hM]
    simp only [mCoeff, Int.toNat_natCast, Int.cast_natCast]
  have hk : ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χk k) t =
      ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int N hN]
    simp only [Int.cast_natCast]
  have hprod :
      (∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) *
      (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I)) *
      (∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I)) =
      ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
        ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
            (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
              (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [mul_assoc]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [← hprod, Qp, Bl, Mal, Nbe, hm, hk]
  change _ = _ * (((∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) * _) * _)
  simp only [bCoeff, ofReal_mul, mul_inv_rev]
  ring
set_option maxHeartbeats 2400000 in
theorem supported_inversion {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (w v : ι → ℝ) (F : ℝ → ℝ → ℂ) (X : ℝ) (K : ℝ → ℝ → ℂ)
    (hsupp : ∀ i ∈ S, c i ≠ 0 → 1 ≤ w i ∧ w i ≤ 16 ∧ 1 ≤ v i ∧ v i ≤ 16)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / X) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => ∑ i ∈ S, c i *
      (F (t / X) s * (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ i ∈ S, c i * K (w i) (v i)) = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let J : ι → ℝ → ℝ → ℂ := fun i s t => F (t / X) s *
    (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
  have hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) := by
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc, zero_mul]
      exact integrable_zero _ _ _
    · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
      exact (hfit (w i) (v i) hw1 hw16 hv1 hv16).1.const_mul (c i)
  have hex := finite_exchange S (fun _ => (1 : ℂ)) (fun i s t => c i * J i s t) hJ
  simp only [one_mul] at hex
  refine ⟨hex.1, hex.2.1, hex.2.2.1, ?_⟩
  change (∑ i ∈ S, c i * K (w i) (v i)) =
    (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t
  rw [hex.2.2.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
    rw [(hfit (w i) (v i) hw1 hw16 hv1 hv16).2]
    simp only [integral_const_mul, J]
    ring
abbrev Triple (X : Data) := Tup X × ℤ × ℤ
noncomputable def triples (X : Data) (M N : ℝ) : Finset (Triple X) :=
  Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)
noncomputable def tripleCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q)
    (α β : ℤ → ℂ) (z : Triple X) : ℂ :=
  bCoeff X Y η μ ρ z.1 * mCoeff q d χm α z.2.1 * (β z.2.2 * χk (z.2.2 : ZMod q))
noncomputable def tripleValue (X : Data) (z : Triple X) : ℝ :=
  (aval z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2 : ℝ)
noncomputable def normalizer (X : Data) (Y M N : ℝ) : ℂ :=
  (((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ)
set_option maxHeartbeats 2400000 in
theorem triple_power (b : ℕ) (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) (t : ℝ) :
    (((b : ℝ) * (m : ℝ) * (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
      (b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) * (k : ℂ) ^ ((t : ℂ) * I) := by
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_nonneg (Nat.cast_nonneg b) hmR) hkR,
    ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg b) hmR]
  simp only [ofReal_natCast, ofReal_intCast]
set_option maxHeartbeats 2400000 in
theorem Qp_packed (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      (normalizer X Y M N)⁻¹ * ∑ z ∈ triples X M N,
        tripleCoeff X Y η μ ρ q d χm χk α β z *
          (tripleValue X z : ℂ) ^ ((t : ℂ) * I) := by
  classical
  rw [Qp_expand X Y M N hM hN]
  congr 1
  simp only [triples, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  have hm0 : 0 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hk0 : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [tripleCoeff, tripleValue, triple_power _ _ _ hm0 hk0]
  ring
set_option maxHeartbeats 2400000 in
theorem triple_nonneg (X : Data) (M N : ℝ) (z : Triple X) (hz : z ∈ triples X M N) :
    0 ≤ tripleValue X z := by
  have h := Finset.mem_product.mp hz
  have hmk := Finset.mem_product.mp h.2
  have hm : 0 ≤ z.2.1 := by have := (Finset.mem_Icc.mp hmk.1).1; omega
  have hk : 0 ≤ z.2.2 := by have := (Finset.mem_Icc.mp hmk.2).1; omega
  have hmR : 0 ≤ (z.2.1 : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (z.2.2 : ℝ) := by exact_mod_cast hk
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmR) hkR
set_option maxHeartbeats 2400000 in
theorem triple_support (X : Data) (Y M N : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (z : Triple X) (hc : tripleCoeff X Y η μ ρ q d χm χk α β z ≠ 0) :
    1 ≤ tripleValue X z / (Y * (M * N)) ∧ tripleValue X z / (Y * (M * N)) ≤ 16 := by
  have hc' := mul_ne_zero_iff.mp hc
  have hbc := (mul_ne_zero_iff.mp hc'.1).1
  have hmc := (mul_ne_zero_iff.mp hc'.1).2
  have hβc := (mul_ne_zero_iff.mp hc'.2).1
  have hαc : α z.2.1 ≠ 0 := by
    intro ha
    simp [mCoeff, ha] at hmc
  have hηc : η ((aval z.1 : ℝ) / Y) ≠ 0 := by
    intro he
    simp [bCoeff, he] at hbc
  have he : 1 ≤ (aval z.1 : ℝ) / Y ∧ (aval z.1 : ℝ) / Y ≤ 4 := by
    constructor
    · by_contra h
      exact hηc (hη _ (Or.inl (lt_of_not_ge h)))
    · by_contra h
      exact hηc (hη _ (Or.inr (lt_of_not_ge h)))
  exact support_interval _ _ _ _ _ _ hY hM hN he (hα _ hαc) (hβ _ hβc)
set_option maxHeartbeats 2400000 in
theorem tensor_powers {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ j ∈ T, 0 ≤ v j)
    (D s t : ℝ) (hD : 0 < D) (F : ℂ) :
    (∑ z ∈ S ×ˢ T, (c z.1 * d z.2) *
      (F * ((u z.1 / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v z.2 / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I))) =
      F * (∑ i ∈ S, c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
        (∑ j ∈ T, d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) *
          (D : ℂ) ^ (-((s : ℂ) * I)) := by
  classical
  calc
    _ = (F * (D : ℂ) ^ (-((s : ℂ) * I))) *
        ∑ i ∈ S, ∑ j ∈ T,
          (c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
            (d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hp := scale_power (u i) (v j) D s t (hu i hi) (hv j hj) hD
      calc
        _ = (c i * d j) * F *
            (((u i / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
              ((v j / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by ring
        _ = _ := by rw [hp]; ring
    _ = _ := by rw [← Finset.sum_mul_sum]; ring
set_option maxHeartbeats 2400000 in
theorem Qp_tensor (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ) (q d₁ d₂ : ℕ)
    (χm χk χr χs : DirichletCharacter ℂ q) (α₁ β₁ α₂ β₂ : ℤ → ℂ)
    (F : ℝ → ℝ → ℂ) (s t : ℝ) :
    F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) =
    (normalizer X Y M N)⁻¹ ^ (2 : ℕ) *
      ∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        (F (t / (M * N)) s *
          ((tripleValue X z.1 / (Y * (M * N)) : ℝ) : ℂ) ^ ((t : ℂ) * I) *
          ((tripleValue X z.2 / (Y * (M * N)) : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
  rw [Qp_packed X Y M N hM.le hN.le, Qp_packed X Y M N hM.le hN.le]
  rw [tensor_powers _ _ _ _ _ _ (triple_nonneg X M N) (triple_nonneg X M N)
    _ _ _ (mul_pos hY (mul_pos hM hN))]
  ring
set_option maxHeartbeats 2400000 in
theorem Qp_kernel (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hZ : normalizer X Y M N ≠ 0) (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ)
    (q d₁ d₂ : ℕ) (χm χk χr χs : DirichletCharacter ℂ q)
    (α₁ β₁ α₂ β₂ : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (K : ℝ → ℝ → ℂ)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα₁ : ∀ m : ℤ, α₁ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₁ : ∀ k : ℤ, β₁ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hα₂ : ∀ m : ℤ, α₂ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₂ : ∀ k : ℤ, β₂ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / (M * N)) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        K (tripleValue X z.1 / (Y * (M * N))) (tripleValue X z.2 / (Y * (M * N)))) =
      (normalizer X Y M N) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let S := triples X M N ×ˢ triples X M N
  let c : Triple X × Triple X → ℂ := fun z =>
    tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
      tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2
  let w : Triple X × Triple X → ℝ := fun z => tripleValue X z.1 / (Y * (M * N))
  let v : Triple X × Triple X → ℝ := fun z => tripleValue X z.2 / (Y * (M * N))
  have hsupp : ∀ z ∈ S, c z ≠ 0 → 1 ≤ w z ∧ w z ≤ 16 ∧ 1 ≤ v z ∧ v z ≤ 16 := by
    intro z hz hc
    obtain ⟨hc1,hc2⟩ := mul_ne_zero_iff.mp hc
    have h1 := triple_support X Y M N η μ₁ ρ₁ q d₁ χm χk α₁ β₁
      hY hM hN hη hα₁ hβ₁ z.1 hc1
    have h2 := triple_support X Y M N η μ₂ ρ₂ q d₂ χr χs α₂ β₂
      hY hM hN hη hα₂ hβ₂ z.2 hc2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  let J : ℝ → ℝ → ℂ := fun s t => ∑ z ∈ S, c z *
    (F (t / (M * N)) s * (w z : ℂ) ^ ((t : ℂ) * I) *
      (v z : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
  have hex := supported_inversion S c w v F (M * N) K hsupp hfit
  let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
    Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
  have hH : ∀ s t, H s t = (normalizer X Y M N)⁻¹ ^ (2 : ℕ) * J s t := by
    intro s t
    exact Qp_tensor X Y M N hY hM hN η μ₁ μ₂ ρ₁ ρ₂ q d₁ d₂ χm χk χr χs
      α₁ β₁ α₂ β₂ F s t
  have hi : Integrable (fun p : ℝ × ℝ => H p.1 p.2) := by
    have hJi : Integrable (fun p : ℝ × ℝ => J p.1 p.2) := hex.1
    have h := hJi.const_mul ((normalizer X Y M N)⁻¹ ^ (2 : ℕ))
    exact h.congr (Filter.Eventually.of_forall (fun p => (hH p.1 p.2).symm))
  refine ⟨hi, hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  have hJ : ∀ s t, J s t = (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
    intro s t
    rw [hH, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ, one_pow, one_mul]
  calc
    _ = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, J s t := hex.2.2.2
    _ = ((M * N : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, ∫ t : ℝ, (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
      simp_rw [hJ]
    _ = _ := by simp only [integral_const_mul]; ring
set_option maxHeartbeats 2400000 in
theorem move_fourth {A B C D : Type*} (SA : Finset A) (SB : Finset B)
    (SC : Finset C) (SD : Finset D) (f : A → B → C → D → ℂ) :
    (∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, ∑ d ∈ SD, f a b c d) =
      ∑ d ∈ SD, ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, f a b c d := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
set_option maxHeartbeats 2400000 in
theorem packed_literal (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ) (q d d' : ℕ)
    (χa χb χm χk χr χs : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hsq : ∀ a : Tup X, Squarefree (aval a)) :
    (∑ z ∈ triples X M N ×ˢ triples X M N,
      (tripleCoeff X Y η ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        q d χm χk α β z.1 *
       tripleCoeff X Y η (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        q d' χr χs (fun m => (starRingEnd ℂ) (α m)) (fun n => (starRingEnd ℂ) (β n)) z.2) *
      ((ψ (-((M * N) * (tripleValue X z.1 / (Y * (M * N)) -
        tripleValue X z.2 / (Y * (M * N)))) / (ν : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * ((M * N) *
          (tripleValue X z.1 / (Y * (M * N)) - tripleValue X z.2 / (Y * (M * N)))) : ℝ) : ℂ)))) =
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η ((aval a : ℝ) / Y) * η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) := by
  classical
  simp only [triples, Finset.sum_product]
  rw [move_fourth]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro kk hkk
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro ss hss
  simp only [tripleCoeff, bCoeff, mCoeff, tripleValue,
    sig_conj_mul_char q χb ξ _ (hsq b), sig_mul_char q χa ξ _ (hsq a)]
  have hkern : (M * N) *
      ((aval b : ℝ) * m * kk / (Y * (M * N)) - (aval a : ℝ) * r * ss / (Y * (M * N))) =
      (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    push_cast
    field_simp
  have hphase : lam *
      ((M * N) * ((aval b : ℝ) * m * kk / (Y * (M * N)) -
        (aval a : ℝ) * r * ss / (Y * (M * N)))) =
      lam * (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    rw [hkern]
    ring
  rw [hphase, hkern]
  have hψ : -((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ) =
      -(((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ)) := by ring
  rw [hψ]
  by_cases hd : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q
  · rw [if_pos hd]
    by_cases hd' : d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q
    · have hab : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q := ⟨hd.1, hd.2, hd'.1, hd'.2⟩
      rw [if_pos hd', if_pos hab]
      simp only [ofReal_mul]
      ring
    · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd' h.2.2
      rw [if_neg hd', if_neg hab]
      ring
  · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
        d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd ⟨h.1, h.2.1⟩
    rw [if_neg hd, if_neg hab]
    ring
set_option maxHeartbeats 2400000 in
theorem kernelSum : ArcsFold.ArcsMJ.KernelSum := by
  classical
  intro X Y M N η ψ ν lam q d d' χa χb χm χk χr χs ξ α β F
    hY hM hN _hν _hq _hd _hdq _hd' _hdq' hV hsq hη hα hβ hF hfit
  have hprod : 0 < ∏ i : Fin X.K, Vb X i := Finset.prod_pos (fun i _ => hV i)
  have hZ : normalizer X Y M N ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (mul_pos (mul_pos hprod hY) hM) hN).ne'
  have hαc : ∀ m : ℤ, (starRingEnd ℂ) (α m) ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
    intro m hm
    apply hα m
    intro h
    exact hm (by simp [h])
  have hβc : ∀ k : ℤ, (starRingEnd ℂ) (β k) ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N := by
    intro k hk
    apply hβ k
    intro h
    exact hk (by simp [h])
  let K : ℝ → ℝ → ℂ := fun u v =>
    (ψ (-((M * N) * (u - v)) / (ν : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (u - v)) : ℝ) : ℂ))
  have hp := Qp_kernel X Y M N hY hM hN hZ η ((ν : ℝ) * lam) (-(ν : ℝ) * lam)
    (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) q d d' χm χk χr χs
    α β (fun m => (starRingEnd ℂ) (α m)) (fun k => (starRingEnd ℂ) (β k))
    F K hη hα hβ hαc hβc hfit
  refine ⟨hF, ?_, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  · intro w w' hw1 hw16 hw'1 hw'16
    have hj := (hfit w w' hw1 hw16 hw'1 hw'16).1
    exact ⟨hj, hj.prod_right_ae, hj.integral_prod_left⟩
  · rw [← packed_literal X Y M N hY hM hN η ψ ν lam q d d' χa χb χm χk χr χs ξ α β hsq]
    change (∑ z ∈ triples X M N ×ˢ triples X M N, _ * K _ _) = _
    rw [hp.2.2.2]
    simp only [normalizer, ofReal_mul]
    ring
end FrozenKernel841
end
section
namespace MajFoldAssembly847
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem root_Y_ge_one {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ}
    {ψ : ℝ → ℝ} {X : Data} {hX : X.K = K0} {k : Kern}
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) : 1 ≤ k.Y := by
  obtain ⟨hB, -⟩ := h
  obtain ⟨-, -, -, -, hY, -⟩ := hB
  exact hY
set_option maxHeartbeats 2400000 in
theorem scalar_cancel (L Y M N Cp A0 E : ℝ) (hL : 0 < L) (hY : Y ≠ 0) :
    4 * L ^ (3 * A0) / Y * (Cp * (Y ^ (2 : ℕ) * M * N) * L ^ (-(E + 3 * A0))) =
      4 * Cp * (Y * M * N) * L ^ (-E) := by
  have hexp : L ^ (3 * A0) * L ^ (-(E + 3 * A0)) = L ^ (-E) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [← hexp]
  field_simp
set_option maxHeartbeats 2400000 in
theorem majAssembly : MajAssembly := by
  intro hQ hP hMeas K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ hθκ hA0 hC
    hE hcY hcθ hcX hv0
  obtain ⟨Cflat0, -, hCf⟩ := hP K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ
    hθκ hA0 hC hE hcY hcθ hcX hv0
  refine ⟨Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Cp, x0, hCp, hx0, hpt⟩ := hCf Cflat hCflat ν hν
  refine ⟨4 * Cp, x0, fun x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC => ?_⟩
  have hx1 : Real.exp 1 ≤ x := le_trans hx0 hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx1
  have hLpos : 0 < Real.log x := by linarith
  have hY1 : 1 ≤ k.Y := root_Y_ge_one hRoot
  have hYpos : 0 < k.Y := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hG := hpt x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC
  obtain ⟨-, -, -, -, -, -, -, hB⟩ := hQ X k (Real.log x) A0 ν M N ξ α β
  have hW : 0 ≤ k.Y ^ (2 : ℕ) * M * N :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hMpos.le) hNpos.le
  have hB0 : 0 ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0)) :=
    mul_nonneg (mul_nonneg hCp.le hW) (Real.rpow_nonneg hLpos.le _)
  have hvol := hMeas (Real.log x) A0 k.Y ν hν hLpos.le hYpos.le
  calc ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖
      ≤ volume.real (M1nu (Real.log x) A0 k.Y ν) *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) := hB _ hB0 hG
    _ ≤ 4 * Real.log x ^ (3 * A0) / k.Y *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) :=
        mul_le_mul_of_nonneg_right hvol hB0
    _ = 4 * Cp * (k.Y * M * N) * Real.log x ^ (-E) := scalar_cancel _ _ _ _ _ _ _ hLpos hYpos.ne'
end MajFoldAssembly847
end
section
namespace MajFoldRoot845
open ArcsFold.ArcsMJ
set_option maxHeartbeats 2400000 in
theorem root_of
    (hParam : ArcParam) (hIntegral : QMajIntegral) (hSplit : S0Split)
    (hChars : CharExpand) (hSig : SigChar) (hConj : AdmConj)
    (hSupport : AdmSupport) (hKernel : KernelSum) (hPoint : ArcPoint)
    (hAssembly : MajAssembly) : Maj := by
  intro hFit hInt hMeas
  have hPointBody : ArcPointBody :=
    hPoint hParam hSplit hChars hSig hConj hSupport hKernel hFit hInt
  exact hAssembly hIntegral hPointBody hMeas
end MajFoldRoot845
end
section
namespace Op844AdmC
open Complex ArcsFold.ArcsAL
set_option maxHeartbeats 2400000 in
lemma conj_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) :
    (starRingEnd ℂ) ((r : ℂ) ^ ((v : ℂ) * I)) = (r : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
  have harg : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  have h := Complex.conj_cpow (r : ℂ) (((-v : ℝ) : ℂ) * I) harg
  rw [Complex.conj_ofReal] at h
  rw [h]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith
set_option maxHeartbeats 2400000 in
lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl
set_option maxHeartbeats 2400000 in
theorem admConj : ArcsFold.ArcsMJ.AdmConj := by
  intro x κ M α _hM hα
  obtain ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨-v, M1, M2, fun n => (starRingEnd ℂ) (g0 n), by rwa [abs_neg], hM1, h12, hM2,
    fun n => by rw [Complex.norm_conj]; exact hg n, fun m => ?_⟩
  show (starRingEnd ℂ) (α m) = _
  rw [hrep m]
  by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
  · rw [if_pos hc, if_pos hc]
    have hpos := window_pos hM1 h12 hM2 hc.1
    have hcp : (starRingEnd ℂ) ((m : ℂ) ^ ((v : ℂ) * I)) = (m : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
      rw [intCast_eq_ofReal]
      exact conj_rpow_I (m : ℝ) hpos v
    have hind : ∀ P : Prop, ∀ [Decidable P],
        (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = (if P then (1 : ℂ) else 0) := by
      intro P _
      split_ifs <;> simp
    rw [map_mul, map_mul, map_mul, hcp, hind, map_intCast]
  · rw [if_neg hc, if_neg hc, map_zero]
end Op844AdmC
end
section
namespace Op844AdmS
open Complex ArcsFold.ArcsAL
set_option maxHeartbeats 2400000 in
lemma norm_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) : ‖(r : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp
set_option maxHeartbeats 2400000 in
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith
set_option maxHeartbeats 2400000 in
lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl
set_option maxHeartbeats 2400000 in
theorem admSupport : ArcsFold.ArcsMJ.AdmSupport := by
  intro x κ M α hα
  obtain ⟨v, M1, M2, g0, _hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · rw [hrep m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [if_neg hc] at hm
      exact absurd rfl hm
  · rw [hrep m]
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [if_pos hc]
      have hpos := window_pos hM1 h12 hM2 hc.1
      have h1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [intCast_eq_ofReal]
        exact norm_rpow_I (m : ℝ) hpos v
      have h3 : ∀ k : ℕ, ‖(((ArithmeticFunction.moebius k : ℤ) : ℂ))‖ ≤ 1 := by
        intro k
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h4 : ∀ P : Prop, ∀ [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ ≤ 1 := by
        intro P _
        split_ifs <;> simp
      rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 * 1 := by
            gcongr
            · exact hg _
            · exact h3 _
            · exact h4 _
        _ = 1 := by ring
    · rw [if_neg hc, norm_zero]
      exact zero_le_one
end Op844AdmS
end
section
namespace Op844Char
open scoped BigOperators
noncomputable section
def tens {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) : ℂ :=
  ∏ i : Fin 6, χ i (u i : ZMod q)
set_option maxHeartbeats 2400000 in
lemma tens_norm {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) :
    ‖tens χ u‖ = 1 := by
  simp only [tens, norm_prod, DirichletCharacter.unit_norm_eq_one, Finset.prod_const_one]
set_option maxHeartbeats 2400000 in
lemma orth1 (q : ℕ) [NeZero q] (v u : (ZMod q)ˣ) :
    (∑ ψ : DirichletCharacter ℂ q, ψ ((v⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u : ZMod q)) =
      if v = u then ((q.totient : ℕ) : ℂ) else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod q)
  rw [ZMod.inv_coe_unit] at h
  rw [h]
  by_cases hvu : v = u
  · rw [if_pos hvu, if_pos (by rw [hvu])]
  · rw [if_neg hvu, if_neg (fun h' => hvu (Units.ext h'))]
set_option maxHeartbeats 2400000 in
lemma orth6 (q : ℕ) [NeZero q] (v u : Fin 6 → (ZMod q)ˣ) :
    (∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u) =
      if v = u then ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) else 0 := by
  have hsplit : ∀ χ : Fin 6 → DirichletCharacter ℂ q,
      tens χ (fun i => (v i)⁻¹) * tens χ u =
        ∏ i : Fin 6, (χ i (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * χ i (u i : ZMod q)) := by
    intro χ
    simp only [tens, Finset.prod_mul_distrib]
  simp only [hsplit]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (ψ : DirichletCharacter ℂ q) =>
    ψ (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u i : ZMod q))]
  simp only [orth1]
  by_cases hvu : v = u
  · subst hvu
    simp
  · rw [if_neg hvu]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ u i := Function.ne_iff.mp hvu
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
def coef (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (χ : Fin 6 → DirichletCharacter ℂ q) :
    ℂ :=
  (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)
set_option maxHeartbeats 2400000 in
lemma totient_pos' (q : ℕ) [NeZero q] : 0 < q.totient :=
  Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
set_option maxHeartbeats 2400000 in
lemma card_units6 (q : ℕ) [NeZero q] :
    Fintype.card (Fin 6 → (ZMod q)ˣ) = q.totient ^ (6 : ℕ) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card_units_eq_totient]
set_option maxHeartbeats 2400000 in
lemma expand (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (u : Fin 6 → (ZMod q)ˣ) :
    f u = ∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u := by
  have hT : ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (totient_pos' q).ne')
  have step : (∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u) =
      (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ,
        f v * ∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u := by
    simp only [coef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [step]
  simp only [orth6, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have key : ∀ z : ℂ, z = (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ *
      (z * ((q.totient : ℕ) : ℂ) ^ (6 : ℕ)) := by
    intro z
    rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  exact key (f u)
set_option maxHeartbeats 2400000 in
lemma coef_norm (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (χ : Fin 6 → DirichletCharacter ℂ q) : ‖coef q f χ‖ ≤ 1 := by
  have hTpos : (0 : ℝ) < ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) :=
    pow_pos (Nat.cast_pos.mpr (totient_pos' q)) _
  have hsum : ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖ ≤
      ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
    calc ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖
        ≤ ∑ v : Fin 6 → (ZMod q)ˣ, ‖f v * tens χ (fun i => (v i)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ _v : Fin 6 → (ZMod q)ˣ, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          rw [norm_mul, tens_norm, mul_one]
          exact hf v
      _ = ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, card_units6, nsmul_eq_mul, mul_one,
            Nat.cast_pow]
  rw [coef, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hTpos, mul_one]
  exact hsum
set_option maxHeartbeats 2400000 in
lemma card_le (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin 6 → DirichletCharacter ℂ q)).card ≤ q ^ (6 : ℕ) := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.pow_le_pow_left (Nat.totient_le q) 6
set_option maxHeartbeats 2400000 in
theorem charExpand : ArcsFold.ArcsMJ.CharExpand := by
  intro q hq f hf
  have : NeZero q := ⟨by omega⟩
  refine ⟨Finset.univ, coef q f, card_le q, fun χ _ => coef_norm q f hf χ, fun u => ?_⟩
  exact expand q f u
end
end Op844Char
end
section
namespace Op844Sig
open scoped BigOperators
set_option maxHeartbeats 2400000 in
lemma char_prod (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : Squarefree n) :
    χ (n : ZMod q) = ∏ p ∈ n.primeFactors, χ (p : ZMod q) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, map_prod]
set_option maxHeartbeats 2400000 in
theorem sigChar : ArcsFold.ArcsMJ.SigChar := by
  intro q χ ξ n hn
  have hχ := char_prod q χ n hn
  refine ⟨?_, ?_⟩
  · show (∏ p ∈ n.primeFactors, (ξ p * χ (p : ZMod q))) =
        (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ]
  · show (∏ p ∈ n.primeFactors, ((starRingEnd ℂ) (ξ p) * χ (p : ZMod q))) =
        (starRingEnd ℂ) (∏ p ∈ n.primeFactors, ξ p) * χ (n : ZMod q)
    rw [Finset.prod_mul_distrib, hχ, map_prod]
end Op844Sig
end
section
namespace S0Gate843
open ArcsFold.ArcsMJ
set_option maxHeartbeats 2400000 in
lemma filt_pos (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = f p := by
  rw [Finsupp.filter_apply, if_pos h]
set_option maxHeartbeats 2400000 in
lemma filt_neg (q : ℕ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ p ∣ q) :
    (f.filter (fun p : ℕ => p ∣ q)) p = 0 := by
  rw [Finsupp.filter_apply, if_neg h]
set_option maxHeartbeats 2400000 in
lemma s0Part_eq_prod (q : ℕ) (n : ℕ) :
    s0Part q n = (n.factorization.filter (fun p : ℕ => p ∣ q)).prod (fun p k => p ^ k) := by
  unfold s0Part Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos q _ p (Finset.mem_filter.mp hp).2]
set_option maxHeartbeats 2400000 in
lemma s0Part_factorization (q : ℕ) (n : ℕ) :
    (s0Part q n).factorization = n.factorization.filter (fun p : ℕ => p ∣ q) := by
  rw [s0Part_eq_prod]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
set_option maxHeartbeats 2400000 in
lemma s0Part_ne_zero (q : ℕ) (n : ℕ) : s0Part q n ≠ 0 := by
  unfold s0Part
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
set_option maxHeartbeats 2400000 in
lemma s0Part_dvd (q : ℕ) (n : ℕ) : s0Part q n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (s0Part_ne_zero q n) hn.ne', s0Part_factorization]
  intro p
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h]
  · rw [filt_neg q _ p h]; exact Nat.zero_le _
set_option maxHeartbeats 2400000 in
lemma s0Part_smooth (q n : ℕ) (p : ℕ) (hp : p ∈ (s0Part q n).primeFactors) : p ∣ q := by
  have h0 : (s0Part q n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp)
      (s0Part_ne_zero q n)).mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [s0Part_factorization] at h0
  by_contra h
  exact h0 (filt_neg q _ p h)
set_option maxHeartbeats 2400000 in
lemma s0Part_rough (q n : ℕ) (hn : n ≠ 0) : Nat.Coprime (n / s0Part q n) q := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hr0 : n / s0Part q n ≠ 0 := by
    intro hz
    have hprod := Nat.mul_div_cancel' (s0Part_dvd q n)
    rw [hz, mul_zero] at hprod
    exact hn hprod.symm
  have hfac : (n / s0Part q n).factorization p = 0 := by
    rw [Nat.factorization_div (s0Part_dvd q n), s0Part_factorization,
      Finsupp.coe_tsub, Pi.sub_apply, filt_pos q _ p hpq, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hp hr0).mp hpn
  omega
set_option maxHeartbeats 2400000 in
lemma s0Part_split (q a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, p ∣ q) (hB : Nat.Coprime b q) :
    s0Part q (a * b) = a := by
  apply Nat.eq_of_factorization_eq (s0Part_ne_zero q _) ha
  intro p
  rw [s0Part_factorization, Nat.factorization_mul ha hb]
  by_cases h : p ∣ q
  · rw [filt_pos q _ p h, Finsupp.add_apply]
    have hz : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      have hc : Nat.Coprime p q := hB.of_dvd_left (Nat.dvd_of_mem_primeFactors hm)
      exact (Nat.prime_of_mem_primeFactors hm).coprime_iff_not_dvd.mp hc h
    omega
  · rw [filt_neg q _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)
noncomputable def weight : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_inv_rev, mul_comm]
set_option maxHeartbeats 2400000 in
lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := inv_nonneg.mpr (Real.sqrt_nonneg _)
set_option maxHeartbeats 2400000 in
lemma prime_sqrt_bounds {p : ℕ} (hp : p.Prime) :
    4 / 3 ≤ Real.sqrt p ∧ 0 < Real.sqrt p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := Real.sq_sqrt (Nat.cast_nonneg p)
  have hn := Real.sqrt_nonneg (p : ℝ)
  constructor <;> nlinarith
set_option maxHeartbeats 2400000 in
lemma weight_prime_lt {p : ℕ} (hp : p.Prime) : ‖weight p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)]
  change (Real.sqrt p)⁻¹ < 1
  exact (inv_lt_one₀ (prime_sqrt_bounds hp).2).mpr (by linarith [(prime_sqrt_bounds hp).1])
set_option maxHeartbeats 2400000 in
lemma factor_le_four {p : ℕ} (hp : p.Prime) : (1 - weight p)⁻¹ ≤ 4 := by
  have hs := prime_sqrt_bounds hp
  have hw : weight p ≤ 3 / 4 := by
    change (Real.sqrt p)⁻¹ ≤ 3 / 4
    rw [inv_eq_one_div, div_le_iff₀ hs.2]
    linarith [hs.1]
  have hpos : 0 < 1 - weight p := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  linarith
set_option maxHeartbeats 2400000 in
lemma series (q : ℕ) :
    Summable (fun n : Nat.factoredNumbers q.primeFactors => weight n) ∧
    (∑' n : Nat.factoredNumbers q.primeFactors, weight n) =
      ∏ p ∈ q.primeFactors, (1 - weight p)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight) (fun {_} hp => weight_prime_lt hp) q.primeFactors
  have hf : q.primeFactors.filter Nat.Prime = q.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  rw [hf] at h
  exact ⟨h.1.of_norm, h.2.tsum_eq⟩
set_option maxHeartbeats 2400000 in
theorem factored_iff (q n : ℕ) (hq : 1 ≤ q) :
    n ∈ Nat.factoredNumbers q.primeFactors ↔
      1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∣ q := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  constructor
  · intro h
    exact ⟨Nat.one_le_iff_ne_zero.mpr h.1, fun p hp => Nat.dvd_of_mem_primeFactors (h.2 hp)⟩
  · intro h
    refine ⟨Nat.one_le_iff_ne_zero.mp h.1, fun p hp => ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h.2 p hp, by omega⟩
set_option maxHeartbeats 2400000 in
lemma split_properties (q m : ℕ) (hm : 1 ≤ m) :
    1 ≤ s0Part q m ∧ s0Part q m ∣ m ∧
      (∀ p ∈ (s0Part q m).primeFactors, p ∣ q) ∧
      Nat.Coprime (m / s0Part q m) q ∧ 1 ≤ m / s0Part q m ∧
      s0Part q m * (m / s0Part q m) = m ∧
      ∀ d : ℕ, 1 ≤ d → d ∣ m → (∀ p ∈ d.primeFactors, p ∣ q) →
        Nat.Coprime (m / d) q → d = s0Part q m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hmul := Nat.mul_div_cancel' (s0Part_dvd q m)
  have hquot : 1 ≤ m / s0Part q m := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at hmul
    exact hm0 hmul.symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr (s0Part_ne_zero q m),
    s0Part_dvd q m, s0Part_smooth q m, s0Part_rough q m hm0, hquot, hmul, ?_⟩
  intro d hd hdiv hsup hcop
  have hquot0 : m / d ≠ 0 := by
    intro hz
    have hh := Nat.mul_div_cancel' hdiv
    rw [hz, mul_zero] at hh
    exact hm0 hh.symm
  have hh := s0Part_split q d (m / d) (Nat.one_le_iff_ne_zero.mp hd) hquot0 hsup hcop
  rw [Nat.mul_div_cancel' hdiv] at hh
  exact hh.symm
set_option maxHeartbeats 2400000 in
lemma series_supported (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} =>
      (Real.sqrt (d.val : ℝ))⁻¹) ∧
    (∑' d : {d : ℕ // 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q},
      (Real.sqrt (d.val : ℝ))⁻¹) =
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have heq : Nat.factoredNumbers q.primeFactors =
      {d : ℕ | 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q} := by
    ext d
    exact factored_iff q d hq
  have hs := series q
  rw [heq] at hs
  exact hs
set_option maxHeartbeats 2400000 in
lemma finite_partial (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤
      ∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  classical
  let S := (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)
  let P : ℕ → Prop := fun d => 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q
  have hS : ∀ d ∈ S, P d := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp h.1).1, h.2⟩
  calc
    _ = ∑ d ∈ S.subtype P, (Real.sqrt (d.val : ℝ))⁻¹ :=
      (Finset.sum_subtype_of_mem (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) hS).symm
    _ ≤ ∑' d : {d : ℕ // P d}, (Real.sqrt (d.val : ℝ))⁻¹ :=
      Summable.sum_le_tsum (S.subtype P)
        (fun d _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (series_supported q hq).1
    _ = _ := (series_supported q hq).2
set_option maxHeartbeats 2400000 in
lemma euler_le_four (q : ℕ) :
    (∏ p ∈ q.primeFactors, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) ≤
      (4 : ℝ) ^ q.primeFactors.card := by
  calc
    _ ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        have h := weight_prime_lt (Nat.prime_of_mem_primeFactors hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg p)] at h
        change 0 ≤ 1 - weight p
        linarith
      · intro p hp
        exact factor_le_four (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp
set_option maxHeartbeats 2400000 in
lemma four_le_square (q : ℕ) (hq : 1 ≤ q) :
    (4 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ (2 : ℕ) := by
  calc
    _ = ∏ _p ∈ q.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (2 : ℕ) := by
      apply Finset.prod_le_prod
      · intro p hp
        norm_num
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        nlinarith
    _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ (2 : ℕ) := Finset.prod_pow _ _ _
    _ ≤ (q : ℝ) ^ (2 : ℕ) := by
      have hle : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
      have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      nlinarith
set_option maxHeartbeats 2400000 in
theorem main : ArcsFold.ArcsMJ.S0Split := by
  intro q hq
  exact ⟨fun m hm => split_properties q m hm, (series_supported q hq).1,
    (series_supported q hq).2, fun B => finite_partial q B hq,
    euler_le_four q, four_le_square q hq⟩
end S0Gate843
end
section
namespace AuditMJ
set_option maxHeartbeats 2400000 in
theorem n24 : ArcsFold.ArcsMJ.ArcParam := ArcsFold.Gate840A.arcParam_holds
set_option maxHeartbeats 2400000 in
theorem n26 : ArcsFold.ArcsMJ.QMajIntegral := ArcsFold.Gate840Q.qMajIntegral_holds
set_option maxHeartbeats 2400000 in
theorem n27 : ArcsFold.ArcsMJ.S0Split := S0Gate843.main
set_option maxHeartbeats 2400000 in
theorem n28 : ArcsFold.ArcsMJ.CharExpand := Op844Char.charExpand
set_option maxHeartbeats 2400000 in
theorem n29 : ArcsFold.ArcsMJ.SigChar := Op844Sig.sigChar
set_option maxHeartbeats 2400000 in
theorem n30 : ArcsFold.ArcsMJ.AdmConj := Op844AdmC.admConj
set_option maxHeartbeats 2400000 in
theorem n31 : ArcsFold.ArcsMJ.AdmSupport := Op844AdmS.admSupport
set_option maxHeartbeats 2400000 in
theorem n32 : ArcsFold.ArcsMJ.KernelSum := FrozenKernel841.kernelSum
set_option maxHeartbeats 2400000 in
theorem n34 : ArcsFold.ArcsMJ.ArcPoint := ArcPointGate839.ArcPoint.arcPoint
set_option maxHeartbeats 2400000 in
theorem n36 : ArcsFold.ArcsMJ.MajAssembly := MajFoldAssembly847.majAssembly
set_option maxHeartbeats 2400000 in
theorem n12 : ArcsFold.ArcsMJ.Maj := MajFoldRoot845.root_of n24 n26 n27 n28 n29 n30 n31 n32 n34 n36
end AuditMJ
end
section
namespace ArcIntRoot824
set_option maxHeartbeats 2400000 in
theorem arcInt_of_parts (hAsm : ArcsFold.ArcsMJ.ArcIntAssembly)
    (hSup : ArcsFold.ArcsMJ.BlSup) (hTail : ArcsFold.ArcsMJ.ArcIntTail)
    (hMain : ArcsFold.ArcsMJ.ArcIntMain) : ArcsFold.ArcsMJ.ArcInt :=
  hAsm hSup hTail hMain
end ArcIntRoot824
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem iter_eq_prod (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm
set_option maxHeartbeats 2400000 in
theorem exists_j (A Bd C : ℝ) : ∃ j : ℕ, 4 < (j : ℝ) ∧ A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 := by
  refine ⟨⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊ + 5, ?_, ?_⟩
  · push_cast
    have := Nat.cast_nonneg (α := ℝ) ⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊
    linarith
  · push_cast
    have h := Nat.lt_floor_add_one (2 * (A + 2 * Bd + 2 * C + 4))
    linarith
set_option maxHeartbeats 2400000 in
theorem arcIntAssembly : ArcsFold.ArcsMJ.ArcIntAssembly := by
  intro hBlSup hTail hMain hMv hL2B
  intro K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX hv0
  obtain ⟨j, hj4, hjA⟩ := exists_j A Bd C
  obtain ⟨Cf1, hT⟩ := hTail hBlSup hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j hj4 hjA
  obtain ⟨Cf2, hM⟩ := hMain hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j
  refine ⟨j, max Cf1 Cf2, ?_⟩
  intro Cflat hCflat
  obtain ⟨K1, x1, h1⟩ := hT Cflat (le_of_max_le_left hCflat)
  obtain ⟨K2, x2, h2⟩ := hM Cflat (le_of_max_le_right hCflat)
  refine ⟨K1 + K2, max x1 x2, ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2'
    hF hFb
  have t1 := h1 x (le_of_max_le_left hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  have t2 := h2 x (le_of_max_le_right hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  dsimp only at t1 t2
  obtain ⟨hInt, hIntT, hBT⟩ := t1
  obtain ⟨hIntM, hBM⟩ := t2
  set H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
    Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
    ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) with hHdef
  set R : ℝ := Real.log x ^ (Bd + 1) with hRdef
  set G1 : ℝ → ℝ → ℂ := fun s t => if R < |s| ∨ M * N * R < |t| then H s t else 0 with hG1
  set G2 : ℝ → ℝ → ℂ := fun s t => if |s| ≤ R ∧ |t| ≤ M * N * R then H s t else 0 with hG2
  have hsplit : ∀ s t : ℝ, H s t = G1 s t + G2 s t := by
    intro s t
    simp only [hG1, hG2]
    by_cases h : R < |s| ∨ M * N * R < |t|
    · have h' : ¬ (|s| ≤ R ∧ |t| ≤ M * N * R) := by
        rintro ⟨ha, hb⟩
        rcases h with h | h <;> linarith
      rw [if_pos h, if_neg h']
      ring
    · have h' : |s| ≤ R ∧ |t| ≤ M * N * R := by
        push_neg at h
        exact h
      rw [if_neg h, if_pos h']
      ring
  have hG1i : Integrable (fun p : ℝ × ℝ => G1 p.1 p.2) := hIntT
  have hG2i : Integrable (fun p : ℝ × ℝ => G2 p.1 p.2) := hIntM
  have key : (∫ s : ℝ, ∫ t : ℝ, H s t) =
      (∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t := by
    rw [iter_eq_prod H hInt, iter_eq_prod G1 hG1i, iter_eq_prod G2 hG2i,
      ← integral_add hG1i hG2i]
    congr 1
    funext p
    exact hsplit p.1 p.2
  show ‖∫ s : ℝ, ∫ t : ℝ, H s t‖ ≤ (K1 + K2) * CF * Real.log x ^ (-A) /
      Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
  rw [key]
  calc ‖(∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t‖
      ≤ ‖∫ s : ℝ, ∫ t : ℝ, G1 s t‖ + ‖∫ s : ℝ, ∫ t : ℝ, G2 s t‖ := norm_add_le _ _
    _ ≤ K1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) +
        K2 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := add_le_add hBT hBM
    _ = (K1 + K2) * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by ring
end ArcIntFold811
end
section
open MeasureTheory Complex
namespace FoldMixing810
set_option maxHeartbeats 2400000 in
lemma weighted_cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h f : α → ℝ} (hh : Integrable h ν) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable (fun x => h x * f x) ν)
    (hf2 : Integrable (fun x => h x * (f x) ^ 2) ν) :
    (∫ x, h x * f x ∂ν) ^ 2 ≤ (∫ x, h x ∂ν) * ∫ x, h x * (f x) ^ 2 ∂ν := by
  have hquad : ∀ z : ℝ, 0 ≤ (∫ x, h x ∂ν) * (z * z) +
      (-2 * ∫ x, h x * f x ∂ν) * z + ∫ x, h x * (f x) ^ 2 ∂ν := by
    intro z
    have hn : 0 ≤ ∫ x, h x * (z - f x) ^ 2 ∂ν :=
      integral_nonneg (fun x => mul_nonneg (hh0 x) (sq_nonneg _))
    have he : (fun x => h x * (z - f x) ^ 2) =
        fun x => h x * (z * z) + (h x * f x) * (-2 * z) + h x * (f x) ^ 2 := by
      funext x; ring
    have hi0 : Integrable (fun x => h x * (z * z)) ν := hh.mul_const _
    have hi1 : Integrable (fun x => (h x * f x) * (-2 * z)) ν := hf.mul_const _
    have his : Integrable (fun x => h x * (z * z) + (h x * f x) * (-2 * z)) ν := hi0.add hi1
    rw [he, integral_add his hf2, integral_add hi0 hi1, integral_mul_const,
      integral_mul_const] at hn
    nlinarith
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith
set_option maxHeartbeats 2400000 in
lemma norm_integral_sq_le {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : ∀ u, ‖f u‖ ≤ 1) :
    ‖∫ u, g u * f u‖ ^ 2 ≤
      (∫ u, ‖g u‖) * ∫ u, ‖g u‖ * ‖f u‖ ^ 2 := by
  have hi1 : Integrable (fun u => ‖g u‖ * ‖f u‖) :=
    hg.norm.mul_bdd (c := 1) hf.norm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => by
      simpa only [norm_norm] using hb u))
  have hi2 : Integrable (fun u => ‖g u‖ * ‖f u‖ ^ 2) :=
    hg.norm.mul_bdd (c := 1) (hf.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (f u), hb u]))
  have hnorm := norm_integral_le_integral_norm (μ := volume) (fun u => g u * f u)
  simp_rw [norm_mul] at hnorm
  have hsq : ‖∫ u, g u * f u‖ ^ 2 ≤ (∫ u, ‖g u‖ * ‖f u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq.trans (weighted_cauchy hg.norm (fun u => norm_nonneg _) hi1 hi2)
set_option maxHeartbeats 2400000 in
lemma mixing_bound {ν : Measure ℝ} [SFinite ν] {g : ℝ → ℂ} (hg : Integrable g)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hb : ∀ u t, ‖f u t‖ ≤ 1) {W : ℝ → ℝ} (hW : Integrable W ν)
    (hW0 : ∀ t, 0 ≤ W t) {R : ℝ}
    (hR : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ∂ν) ≤ (∫ u, ‖g u‖) ^ 2 * R := by
  let H : ℝ × ℝ → ℝ := fun p => ‖g p.1‖ * (‖f p.1 p.2‖ ^ 2 * W p.2)
  have hprod : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * W p.2) (volume.prod ν) :=
    hg.norm.mul_prod hW
  have hHi : Integrable H (volume.prod ν) := by
    apply hprod.mono
    · exact hg.norm.aestronglyMeasurable.comp_fst.mul
        ((hf.norm.pow 2).aestronglyMeasurable.mul hW.aestronglyMeasurable.comp_snd)
    · apply Filter.Eventually.of_forall
      intro p
      dsimp [H]
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (hW0 p.2))),
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (hW0 p.2))]
      have hsq : ‖f p.1 p.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f p.1 p.2), hb p.1 p.2]
      nlinarith [mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2),
        mul_nonneg (mul_nonneg (norm_nonneg (g p.1)) (hW0 p.2)) (show 0 ≤ 1 - ‖f p.1 p.2‖ ^ 2 by linarith)]
  have hi : Integrable (fun t => ∫ u, H (u,t)) ν := hHi.integral_prod_right
  have hpoint : ∀ t, ‖∫ u, g u * f u t‖ ^ 2 * W t ≤ (∫ u, ‖g u‖) * ∫ u, H (u,t) := by
    intro t
    have hft : Continuous (fun u => f u t) := hf.comp (continuous_id.prodMk continuous_const)
    have hs := mul_le_mul_of_nonneg_right (norm_integral_sq_le hg hft (fun u => hb u t)) (hW0 t)
    have he : (∫ u, H (u,t)) = (∫ u, ‖g u‖ * ‖f u t‖ ^ 2) * W t := by
      simp only [H, ← mul_assoc]
      exact integral_mul_const _ _
    rw [he]
    nlinarith
  have hleft0 : ∀ᵐ t ∂ν, 0 ≤ ‖∫ u, g u * f u t‖ ^ 2 * W t :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))
  calc
    _ ≤ ∫ t, (∫ u, ‖g u‖) * (∫ u, H (u,t)) ∂ν :=
      integral_mono_of_nonneg hleft0
        (hi.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = (∫ u, ‖g u‖) * ∫ u, ∫ t, H (u,t) ∂ν := by
      rw [integral_const_mul]
      congr 1
      exact (integral_integral_swap (μ := volume) (ν := ν)
        (f := fun u t => H (u,t)) hHi).symm
    _ ≤ (∫ u, ‖g u‖) ^ 2 * R := by
      have he : ∀ u, (∫ t, H (u,t) ∂ν) = ‖g u‖ * ∫ t, ‖f u t‖ ^ 2 * W t ∂ν := by
        intro u
        exact integral_const_mul (μ := ν) ‖g u‖ (fun t => ‖f u t‖ ^ 2 * W t)
      have hn : 0 ≤ ∫ u, ‖g u‖ := integral_nonneg (fun u => norm_nonneg _)
      have hle : (∫ u, ∫ t, H (u,t) ∂ν) ≤ (∫ u, ‖g u‖) * R := by
        rw [← integral_mul_const]
        apply integral_mono hHi.integral_prod_left (hg.norm.mul_const R)
        intro u
        change (∫ t, H (u,t) ∂ν) ≤ ‖g u‖ * R
        rw [he]
        exact mul_le_mul_of_nonneg_left (hR u) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hle hn]
set_option maxHeartbeats 2400000 in
lemma finite_sum_bound {ι : Type*} (J : Finset ι) {ν : Measure ℝ}
    {F : ι → ℝ → ℂ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖F n t‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖F n t‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ∂ν) ≤ (J.card : ℝ) ^ 2 * R := by
  classical
  have hp : ∀ t, ‖∑ n ∈ J, F n t‖ ^ 2 * W t ≤
      (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t := by
    intro t
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J (fun n => F n t)) 2
    have hsq := hnorm.trans (sq_sum_le_card_mul_sum_sq (s := J) (f := fun n => ‖F n t‖))
    have := mul_le_mul_of_nonneg_right hsq (hW t)
    simpa only [Finset.sum_mul, mul_assoc] using this
  calc
    _ ≤ ∫ t, (J.card : ℝ) * ∑ n ∈ J, ‖F n t‖ ^ 2 * W t ∂ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW t)))
        ((integrable_finsetSum J hi).const_mul _) (Filter.Eventually.of_forall hp)
    _ = (J.card : ℝ) * ∑ n ∈ J, ∫ t, ‖F n t‖ ^ 2 * W t ∂ν := by
      rw [integral_const_mul, integral_finsetSum J hi]
    _ ≤ (J.card : ℝ) ^ 2 * R := by
      have hh := Finset.sum_le_sum hR
      simp only [Finset.sum_const, nsmul_eq_mul] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (J.card : ℝ) by positivity)]
end FoldMixing810
end
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV
namespace FoldAssembly810
set_option maxHeartbeats 2400000 in
lemma phase_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => (a : ℂ) ^ ((t : ℂ) * I)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)]
  fun_prop
set_option maxHeartbeats 2400000 in
lemma dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finset_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (phase_continuous hn0)
set_option maxHeartbeats 2400000 in
lemma ps_continuous (P : ℝ) (A : Finset ℕ) (v : ℕ → ℂ)
    (hA : ∀ p ∈ A, p.Prime) : Continuous (Ps P A v) := by
  unfold Ps
  apply continuous_const.mul
  apply continuous_finset_sum
  intro p hp
  exact continuous_const.mul (phase_continuous (by exact_mod_cast (hA p hp).pos))
noncomputable def bandS (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) (t : ℝ) : ℂ :=
  ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)
set_option maxHeartbeats 2400000 in
lemma bandS_continuous (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) : Continuous (bandS X ρ i) := by
  unfold bandS
  apply continuous_const.mul
  apply continuous_finset_sum
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  exact (continuous_const.mul (phase_continuous (by exact_mod_cast hprime.pos))).div_const _
set_option maxHeartbeats 2400000 in
lemma norm_prod_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (i0 : ι) : ‖∏ i, a i‖ ≤ ‖a i0‖ := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∏ i ∈ Finset.univ.erase i0, ‖a i‖ ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => ha i)
  simpa using mul_le_mul_of_nonneg_left hrest (norm_nonneg (a i0))
set_option maxHeartbeats 2400000 in
lemma piece_integral_bound {X : Data} {ρ : ℕ → ℂ} {i : Fin X.K} {v0 : ℝ}
    (hv0 : 0 < v0) (hv : v0 ≤ Vb X i) {J : Finset ℕ} {pv : ℕ → ℝ}
    {ps : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ}
    (hsum : ∀ τ : ℝ, (∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
      ∑ n ∈ J, Ps (pv n) (ps n) (w n) τ)
    {ν : Measure ℝ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (u : ℝ)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
  have hV : 0 < Vb X i := hv0.trans_le hv
  have hiden : ∀ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t =
      (Vb X i)⁻¹ ^ 2 * (‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) := by
    intro t
    simp only [bandS, hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hV, mul_pow, mul_assoc]
  simp_rw [hiden]
  rw [integral_const_mul]
  have hbound := FoldMixing810.finite_sum_bound J hW hi hR
  have hnonneg : 0 ≤ (∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) :=
    integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (hW t))
  have hinv : (Vb X i)⁻¹ ≤ v0⁻¹ := (inv_le_inv₀ hV hv0).mpr hv
  have hinvsq := pow_le_pow_left₀ (inv_nonneg.mpr hV.le) hinv 2
  calc
    _ ≤ v0⁻¹ ^ 2 * ∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν :=
      mul_le_mul_of_nonneg_right hinvsq hnonneg
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound (sq_nonneg v0⁻¹)
end FoldAssembly810
end
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV
namespace FoldAssembly810
set_option maxHeartbeats 2400000 in
theorem assembly : ArcsFold.ArcsMJ.ArcL2BAssembly := by
  classical
  intro hG hFactor hPieces hAL
  intro K0 hK0 c κ θ Bq Bt Bm C Ad cY cX v0 η hη hηs hc hκ hκ1 hθ hθ1
    hBq hBt hBm hC hAd hcY hcX hv0
  obtain ⟨Cg, hCg, hG⟩ := hG η hη hηs
  let Ad' := Ad + θ + 2 * Bm
  have hAd' : 0 < Ad' := by dsimp [Ad']; positivity
  obtain ⟨CF0, hAL⟩ := hAL Bq Bt C Ad' κ θ cX hBq hBt hC hAd' hκ hκ1 hθ hθ1 hcX
  refine ⟨max 1 CF0, ?_⟩
  intro Cflat hCF
  have hCF1 : 1 ≤ Cflat := (le_max_left _ _).trans hCF
  obtain ⟨Ka, xa, hAL⟩ := hAL Cflat ((le_max_right _ _).trans hCF)
  let Kp := max Ka 1
  refine ⟨64 * Cg ^ 2 * Kp / v0 ^ 2, max xa (Real.exp (Real.exp 1)), ?_⟩
  intro x hx X hX k M N μ q s0 χm χk ρ α β hBH hw hV hq hqL hs0 hs0q hM hN hMN hμ hρ hα hβ hβb
  let L := Real.log x
  have hxbase : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxbase
  have hL : Real.exp 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos _) hxbase
  have hL1 : 1 ≤ L := (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL1
  have hMp : 0 < M := (Real.rpow_pos_of_pos hx0 _).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  let T := M * N * L ^ Bt
  have hT : 0 < T := by dsimp [T]; positivity
  let ν : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  let W : ℝ → ℝ := fun t => ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
  have hW0 : ∀ t, 0 ≤ W t := fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWc : Continuous W := by
    have hm : Continuous (Mal M q s0 χm α) := continuous_const.mul (dpoly_continuous _ _)
    have hn : Continuous (Nbe N q χk β) := continuous_const.mul (dpoly_continuous _ _)
    exact (hm.norm.pow 2).mul (hn.norm.pow 2)
  have hWi : Integrable W ν := hWc.continuousOn.integrableOn_Icc
  have hKp : 0 < Kp := lt_of_lt_of_le (by norm_num) (le_max_right Ka 1)
  let R := Kp * L ^ (-(2 * Ad')) / (s0 : ℝ)
  have hs0p : 0 < (s0 : ℝ) := by exact_mod_cast hs0
  have hRp : 0 < R := by dsimp [R]; positivity
  let i0 : Fin X.K := ⟨0, by omega⟩
  obtain ⟨gh, hghform, hghi, hghbound, hInv⟩ := hG μ
  obtain ⟨hS, hFactor⟩ := hFactor K0 hK0 c κ Cflat cY L X hX k hc
    (by linarith) hL1 hBH η μ ρ gh hρ hghi hInv
  change ∀ i t, ‖bandS X ρ i t‖ ≤ 1 at hS
  let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp (X.w i0)
  let ps : ℕ → Finset ℕ := fun n => (P X i0).filter
    (fun p : ℕ => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
  let wt : ℕ → ℕ → ℂ := fun n p => if pv n ≤ (p : ℝ) then ρ p * (pv n : ℂ) / (p : ℂ) else 0
  obtain ⟨J, hcard, hcover, hdis, hdata, hsum⟩ :=
    hPieces K0 hK0 c κ Cflat cY L θ X hX k hc hCF1 hL hBH hw ρ hρ i0
  have hpiece : ∀ u n, n ∈ J → (∫ t, ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R := by
    intro u n hn
    rcases hdata n hn with ⟨hp, hplo, hplog, hplogL, hps, hwt, hwtval⟩
    have ht := hAL x ((le_max_left _ _).trans hx) M N (pv n) u q s0 χm χk (ps n) (wt n) α β
      hq hqL hs0 hs0q hM hN hMN hplo hplogL hps hwt hα hβ hβb
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc] at ht
    have hKa : Ka ≤ Kp := le_max_left _ _
    have hreplace : Ka * L ^ (-(2 * Ad')) / (s0 : ℝ) ≤ R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKa (Real.rpow_pos_of_pos hL0 _).le) hs0p.le
    apply le_trans ?_ hreplace
    simpa only [ν, W, mul_assoc] using ht
  have hpiecei : ∀ u n, n ∈ J → Integrable (fun t => ‖Ps (pv n) (ps n) (wt n) (t + u)‖ ^ 2 * W t) ν := by
    intro u n hn
    have hp : Continuous (Ps (pv n) (ps n) (wt n)) :=
      ps_continuous _ _ _ (fun p hp => ((hdata n hn).2.2.2.2.1 p hp).1)
    exact (((hp.comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hBH.2.2.2.2.1
  let f : ℝ → ℝ → ℂ := fun u t => (k.Y : ℂ) ^ (-((u : ℂ) * I)) * ∏ i, bandS X ρ i (t + u)
  have hfc : Continuous (Function.uncurry f) := by
    have hy : Continuous (fun u : ℝ => (k.Y : ℂ) ^ (-((u : ℂ) * I))) := by
      simpa only [Function.comp_def, Complex.ofReal_neg, neg_mul] using
        (phase_continuous hY).comp continuous_neg
    exact (hy.comp continuous_fst).mul (continuous_finset_prod _ (fun i _ =>
      (bandS_continuous X ρ i).comp (continuous_snd.add continuous_fst)))
  have hf1 : ∀ u t, ‖f u t‖ ≤ ‖bandS X ρ i0 (t + u)‖ := by
    intro u t
    have hnY : ‖(k.Y : ℂ) ^ (-((u : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
      simp
    dsimp [f]
    rw [norm_mul, hnY, one_mul]
    exact norm_prod_le_factor _ (fun i => hS i (t + u)) i0
  have hfb : ∀ u t, ‖f u t‖ ≤ 1 := fun u t => (hf1 u t).trans (hS _ _)
  have hslice : ∀ u, (∫ t, ‖f u t‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
    intro u
    have hi : Integrable (fun t => ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t) ν :=
      ((((bandS_continuous X ρ i0).comp (continuous_id.add continuous_const)).norm.pow 2).mul hWc).continuousOn.integrableOn_Icc
    calc
      _ ≤ ∫ t, ‖bandS X ρ i0 (t + u)‖ ^ 2 * W t ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW0 t))) hi
          (Filter.Eventually.of_forall (fun t => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hf1 u t) 2) (hW0 t)))
      _ ≤ _ := piece_integral_bound hv0 (hV i0) hsum hW0 u (hpiecei u) (hpiece u)
  have hmix := FoldMixing810.mixing_bound hghi hfc hfb hWi hW0 hslice
  have htarget : (∫ t in (-T)..T, ‖ArcsFold.ArcsMJ.Bl X k.Y η μ ρ t‖ ^ 2 *
      ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
      (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    convert! hmix using 1
    congr 1
    funext t
    rw [(hFactor t).2]
    simp only [f, bandS, W, mul_assoc]
  have hLbm : 1 ≤ L ^ Bm := Real.one_le_rpow hL1 hBm.le
  have hH : (∫ u, ‖gh u‖) ≤ 4 * Cg * (L ^ Bm) ^ 2 := by
    have hs : (1 + |μ|) ^ 2 ≤ 4 * (L ^ Bm) ^ 2 := by nlinarith only [abs_nonneg μ, hμ, hLbm]
    exact hghbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs hCg.le])
  have hH0 : 0 ≤ ∫ u, ‖gh u‖ := integral_nonneg (fun u => norm_nonneg _)
  have hHsq := pow_le_pow_left₀ hH0 hH 2
  have hcardsq := pow_le_pow_left₀ (Nat.cast_nonneg J.card) hcard 2
  have hnum : (∫ u, ‖gh u‖) ^ 2 * (v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R) ≤
      (4 * Cg * (L ^ Bm) ^ 2) ^ 2 * (v0⁻¹ ^ 2 * (2 * L ^ θ) ^ 2 * R) := by
    apply mul_le_mul hHsq
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardsq (sq_nonneg _)) hRp.le
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hRp.le
    · exact sq_nonneg _
  apply htarget.trans (hnum.trans_eq ?_)
  have hpows : (L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad')) = L ^ (-(2 * Ad)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    dsimp [Ad']
    ring
  dsimp [R]
  calc
    _ = (64 * Cg ^ 2 * Kp / v0 ^ 2) *
        ((L ^ Bm) ^ (4 : ℕ) * (L ^ θ) ^ (2 : ℕ) * L ^ (-(2 * Ad'))) / (s0 : ℝ) := by ring
    _ = _ := by rw [hpows]
end FoldAssembly810
end
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd
namespace FoldProof810
set_option maxHeartbeats 2400000 in
lemma factor_band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩
set_option maxHeartbeats 2400000 in
lemma phase_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp
set_option maxHeartbeats 2400000 in
lemma finite_monotone {k : ℕ} {f : Fin k → ℝ}
    (hf : ∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → f i ≤ f j) : Monotone f := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ k => exact Fin.monotone_iff_le_succ.mpr (fun i => hf _ _ rfl)
set_option maxHeartbeats 2400000 in
lemma band_separation {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) :
    ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
  have hw : ∀ i, 0 ≤ X.w i := fun i =>
    (mul_nonneg hCf (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hm : Monotone X.w := finite_monotone (fun i j hij => by
    have := hB.2.1 i j hij
    nlinarith [hw i])
  intro i j hij
  let r : Fin X.K := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt (Nat.succ_le_of_lt hij) this⟩
  have hstep := hB.2.1 i r rfl
  have hrj : r ≤ j := Nat.succ_le_of_lt hij
  have := hm hrj
  nlinarith [hw i]
set_option maxHeartbeats 2400000 in
lemma tuple_injective {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (hc : 2 ≤ c) (hCf : 0 ≤ Cflat)
    (hL : 1 ≤ L) (hB : BHyp K0 hK0 c κ Cflat cY L X hX k) (b : Tup X) :
    Function.Injective (fun i => (b i).val) := by
  intro i j heq
  by_contra hne
  have key : ∀ i j : Fin X.K, i < j → (b i).val < (b j).val := by
    intro i j hij
    have hi := (factor_band_mem_bounds hB (b i).property).2.2
    have hj := (factor_band_mem_bounds hB (b j).property).2.1
    have hs := Real.exp_le_exp.mpr (band_separation hc hCf hL hB i j hij)
    exact_mod_cast hi.trans_lt (hs.trans_lt hj)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (ne_of_lt (key i j hij)) heq
  · exact (ne_of_gt (key j i hji)) heq
set_option maxHeartbeats 2400000 in
lemma tuple_prime {X : Data} (b : Tup X) (i : Fin X.K) : (b i).val.Prime :=
  (Finset.mem_filter.mp (b i).property).2
set_option maxHeartbeats 2400000 in
lemma tuple_pos {X : Data} (b : Tup X) : 0 < aval b := by
  exact Finset.prod_pos (fun i _ => (tuple_prime b i).pos)
set_option maxHeartbeats 2400000 in
lemma sig_tuple {X : Data} (b : Tup X) (hb : Function.Injective (fun i => (b i).val))
    (ρ : ℕ → ℂ) : sig ρ (aval b) = ∏ i, ρ (b i).val := by
  classical
  have himg : (∏ p ∈ Finset.univ.image (fun i => (b i).val), p) = aval b := by
    rw [Finset.prod_image (fun _ _ _ _ h => hb h)]
    rfl
  have hp : ∀ p ∈ Finset.univ.image (fun i => (b i).val), Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact tuple_prime b i
  rw [sig, ← himg, Nat.primeFactors_prod hp, Finset.prod_image (fun _ _ _ _ h => hb h)]
set_option maxHeartbeats 2400000 in
lemma nat_prod_cpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, a i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        Finset.prod_insert hi, ih]
set_option maxHeartbeats 2400000 in
lemma tuple_factor_sum {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) =
      ∏ i : Fin X.K, ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ) := by
  classical
  have hterm : ∀ b : Tup X,
      sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) =
        ∏ i, ρ (b i).val * ((b i).val : ℂ) ^ ((t : ℂ) * I) / ((b i).val : ℂ) := by
    intro b
    rw [sig_tuple b (hinj b), aval, nat_prod_cpow, Nat.cast_prod,
      Finset.prod_div_distrib, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin X.K) (p : {p // p ∈ P X i}) =>
    ρ p.val * (p.val : ℂ) ^ ((t : ℂ) * I) / (p.val : ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  exact Finset.sum_coe_sort (P X i) (fun (p : ℕ) => ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ))
set_option maxHeartbeats 2400000 in
lemma band_sum_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ Vb X i := by
  calc
    _ ≤ ∑ p ∈ P X i, ‖ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      rw [norm_div, norm_mul, show ‖(p : ℂ) ^ ((t : ℂ) * I)‖ = 1 by
        exact phase_norm hp0 t, mul_one, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hρ p) hp0.le
set_option maxHeartbeats 2400000 in
lemma normalized_band_norm {X : Data} (ρ : ℕ → ℂ) (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    (i : Fin X.K) (t : ℝ) :
    ‖((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)‖ ≤ 1 := by
  have hv : 0 ≤ Vb X i := Finset.sum_nonneg (fun p _ => by positivity)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  calc
    _ ≤ (Vb X i)⁻¹ * Vb X i :=
      mul_le_mul_of_nonneg_left (band_sum_norm ρ hρ i t) (inv_nonneg.mpr hv)
    _ ≤ 1 := by
      by_cases hz : Vb X i = 0
      · simp [hz]
      · rw [inv_mul_cancel₀ hz]
end FoldProof810
end
section
open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd
namespace FoldProof810
set_option maxHeartbeats 2400000 in
lemma normalized_product {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val)) (t : ℝ) :
    (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
      ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ *
        ∑ b : Tup X, sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ) := by
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Complex.ofReal_prod,
    tuple_factor_sum ρ hinj t]
set_option maxHeartbeats 2400000 in
lemma mellin_shift {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) (t u : ℝ) :
    (Y : ℂ) ^ (-((u : ℂ) * I)) * (a : ℂ) ^ (((t + u : ℝ) : ℂ) * I) =
      (a : ℂ) ^ ((t : ℂ) * I) * ((a / Y : ℝ) : ℂ) ^ ((u : ℂ) * I) := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ hac, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg ha.le hY.le, Complex.cpow_neg]
  ring
set_option maxHeartbeats 2400000 in
lemma bl_integrand_expand {X : Data} (ρ : ℕ → ℂ)
    (hinj : ∀ b : Tup X, Function.Injective (fun i => (b i).val))
    {Y : ℝ} (hY : 0 < Y) (gh : ℝ → ℂ) (t u : ℝ) :
    gh u * (Y : ℂ) ^ (-((u : ℂ) * I)) *
      (∏ i : Fin X.K, ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i,
        ρ p * (p : ℂ) ^ (((t + u : ℝ) : ℂ) * I) / (p : ℂ)) =
      ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ∑ b : Tup X,
        (gh u * (((aval b : ℝ) / Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
          (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ)) := by
  rw [normalized_product ρ hinj]
  rw [mul_left_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have ha : 0 < (aval b : ℝ) := by exact_mod_cast tuple_pos b
  have hs := mellin_shift ha hY t u
  push_cast at hs ⊢
  linear_combination (∏ i : Fin X.K, (Vb X i : ℂ))⁻¹ * gh u * sig ρ (aval b) / (aval b : ℂ) * hs
set_option maxHeartbeats 2400000 in
theorem blFactor : ArcsFold.ArcsMJ.BlFactor := by
  classical
  intro K0 hK0 c κ Cflat cY L X hX k hc hCf hL hB η0 μ ρ gh hρ hgh hInv
  dsimp only
  refine ⟨normalized_band_norm ρ hρ, ?_⟩
  intro t
  have hY : 0 < k.Y := lt_of_lt_of_le (by norm_num) hB.2.2.2.2.1
  have hinj := tuple_injective hc hCf hL hB
  have ha : ∀ b : Tup X, 0 < (aval b : ℝ) := fun b => by exact_mod_cast tuple_pos b
  have hi : ∀ b : Tup X, Integrable (fun u : ℝ =>
      (gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) *
        (sig ρ (aval b) * (aval b : ℂ) ^ ((t : ℂ) * I) / (aval b : ℂ))) := by
    intro b
    exact ((hInv _ (div_pos (ha b) hY)).1).mul_const _
  have heq := bl_integrand_expand ρ hinj hY gh t
  constructor
  · simp_rw [heq]
    exact (integrable_finset_sum _ (fun b _ => hi b)).const_mul _
  · simp_rw [heq]
    rw [integral_const_mul, integral_finset_sum _ (fun b _ => hi b)]
    simp_rw [integral_mul_const]
    have hv : ∀ b : Tup X,
        (∫ u : ℝ, gh u * (((aval b : ℝ) / k.Y : ℝ) : ℂ) ^ ((u : ℂ) * I)) =
        ((aval b : ℝ) / k.Y * η0 ((aval b : ℝ) / k.Y) : ℝ) *
          Complex.exp (2 * Real.pi * I * ((μ * ((aval b : ℝ) / k.Y) : ℝ) : ℂ)) := by
      intro b
      exact (hInv _ (div_pos (ha b) hY)).2.symm
    simp_rw [hv]
    rw [ArcsFold.ArcsMJ.Bl, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hac : (aval b : ℂ) ≠ 0 := by exact_mod_cast (tuple_pos b).ne'
    have hYc : (k.Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    push_cast
    simp only [mul_div_assoc]
    field_simp
end FoldProof810
end
section
namespace FoldSup810
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem norm_sig_le (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1) (n : ℕ) : ‖sig ρ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun p _ => hρ p)
set_option maxHeartbeats 2400000 in
theorem norm_exp_phase (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
set_option maxHeartbeats 2400000 in
theorem norm_natCast_cpow_tI (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖((n : ℂ)) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp
set_option maxHeartbeats 2400000 in
theorem aval_pos (X : Data) (b : Tup X) : 0 < aval b := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h := (b i).2
  simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
  exact h.2.pos
set_option maxHeartbeats 2400000 in
theorem sum_inv_aval (X : Data) :
    (∑ b : Tup X, (1 : ℝ) / (aval b : ℝ)) = ∏ i : Fin X.K, Vb X i := by
  have h1 : ∀ b : Tup X, (1 : ℝ) / (aval b : ℝ) = ∏ i, (1 : ℝ) / ((b i).1 : ℝ) := by
    intro b
    unfold aval
    rw [Nat.cast_prod]
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
  simp_rw [h1]
  unfold Vb
  have h2 : ∀ i : Fin X.K, (∑ p ∈ P X i, (1 : ℝ) / (p : ℝ)) =
      ∑ p : {p // p ∈ P X i}, (1 : ℝ) / ((p : ℕ) : ℝ) :=
    fun i => (Finset.sum_coe_sort (P X i) (fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
  rw [Finset.prod_congr rfl (fun i _ => h2 i)]
  rw [Fintype.prod_sum (fun i (p : {p // p ∈ P X i}) => (1 : ℝ) / ((p : ℕ) : ℝ))]
set_option maxHeartbeats 2400000 in
theorem blSup : ArcsFold.ArcsMJ.BlSup := by
  intro η0 hη0 hsupp X Y μ ρ hY hρ t
  set S := sSup (Set.range (fun y : ℝ => |η0 y|)) with hS
  have hcs : HasCompactSupport (fun y : ℝ => |η0 y|) := by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 4))
    intro y hy
    simp only [Set.mem_Icc, not_and_or, not_le] at hy
    simp [hsupp y hy]
  have hbdd : BddAbove (Set.range (fun y : ℝ => |η0 y|)) :=
    (continuous_abs.comp hη0).bddAbove_range_of_hasCompactSupport hcs
  have hle : ∀ y, |η0 y| ≤ S := fun y => le_csSup hbdd ⟨y, rfl⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hle 0)
  have hV0 : 0 ≤ ∏ i : Fin X.K, Vb X i :=
    Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun p _ => by positivity))
  set T : Tup X → ℂ := fun b => sig ρ (aval b) * ((η0 ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I) with hT
  have hterm : ∀ b : Tup X, Y⁻¹ * ‖T b‖ ≤ 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by
    intro b
    have hn := aval_pos X b
    have hnR : (0 : ℝ) < (aval b : ℝ) := by exact_mod_cast hn
    simp only [hT]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_phase, norm_natCast_cpow_tI _ hn,
      Complex.norm_real, Real.norm_eq_abs]
    have hsig := norm_sig_le ρ hρ (aval b)
    have hsig0 := norm_nonneg (sig ρ (aval b))
    by_cases hz : η0 ((aval b : ℝ) / Y) = 0
    · rw [hz]
      simp only [abs_zero, mul_zero, mul_one]
      positivity
    · have h4 : (aval b : ℝ) / Y ≤ 4 := by
        by_contra hcon
        exact hz (hsupp _ (Or.inr (lt_of_not_ge hcon)))
      have h4' : (aval b : ℝ) ≤ 4 * Y := by
        rw [div_le_iff₀ hY] at h4
        exact h4
      have hYn : Y⁻¹ ≤ 4 / (aval b : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hY hnR]
        linarith
      have habs := hle ((aval b : ℝ) / Y)
      have habs0 := abs_nonneg (η0 ((aval b : ℝ) / Y))
      calc Y⁻¹ * (‖sig ρ (aval b)‖ * |η0 ((aval b : ℝ) / Y)| * 1 * 1)
          ≤ (4 / (aval b : ℝ)) * (1 * S) := by
            apply mul_le_mul hYn _ (by positivity) (by positivity)
            nlinarith
        _ = 4 * S * ((1 : ℝ) / (aval b : ℝ)) := by ring
  have hsum : Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ 4 * S * ∏ i : Fin X.K, Vb X i := by
    calc Y⁻¹ * ‖∑ b : Tup X, T b‖ ≤ Y⁻¹ * ∑ b : Tup X, ‖T b‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hY.le)
      _ = ∑ b : Tup X, Y⁻¹ * ‖T b‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ b : Tup X, 4 * S * ((1 : ℝ) / (aval b : ℝ)) := Finset.sum_le_sum (fun b _ => hterm b)
      _ = 4 * S * ∑ b : Tup X, (1 : ℝ) / (aval b : ℝ) := by rw [Finset.mul_sum]
      _ = 4 * S * ∏ i : Fin X.K, Vb X i := by rw [sum_inv_aval]
  have hBl : Bl X Y η0 μ ρ t = ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
      ∑ b : Tup X, T b := rfl
  rw [hBl, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hV0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, mul_assoc]
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0]
    simp only [inv_zero, zero_mul]
    positivity
  · calc (∏ i : Fin X.K, Vb X i)⁻¹ * (Y⁻¹ * ‖∑ b : Tup X, T b‖)
        ≤ (∏ i : Fin X.K, Vb X i)⁻¹ * (4 * S * ∏ i : Fin X.K, Vb X i) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hV0)
      _ = 4 * S := by field_simp
end FoldSup810
end
section
namespace FoldFit810
open Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem scale_threshold (X0 Bd x M N : ℝ) (hBd : 0 ≤ Bd)
    (hx : max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)) ≤ x)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N) :
    1 ≤ Real.log x ^ Bd ∧ 0 < M * N ∧ X0 ≤ M * N := by
  have hex : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hex
  have hlog : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hex
    simpa only [Real.log_exp] using this
  have hT : 0 ≤ max X0 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hcube : max X0 1 ≤ x ^ (1 / 3 : ℝ) := by
    calc
      max X0 1 = ((max X0 1) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        simpa only [one_div, Nat.cast_ofNat] using
          (Real.pow_rpow_inv_natCast hT (by norm_num : (3 : ℕ) ≠ 0)).symm
      _ ≤ x ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hT _) ((le_max_right _ _).trans hx) (by norm_num)
  have hroot : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hprod : x ^ (1 / 3 : ℝ) ≤ M * N := by
    calc
      x ^ (1 / 3 : ℝ) = x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      _ ≤ M * N := mul_le_mul hM hN hroot.le (hroot.le.trans hM)
  exact ⟨Real.one_le_rpow hlog hBd,
    mul_pos (hroot.trans_le hM) (hroot.trans_le hN),
    (le_max_left _ _).trans (hcube.trans hprod)⟩
set_option maxHeartbeats 2400000 in
theorem norm_phase (w t : ℝ) (hw : 0 < w) :
    ‖(w : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp
set_option maxHeartbeats 2400000 in
theorem continuous_phase (w : ℝ) (hw : 0 < w) :
    Continuous (fun t : ℝ => (w : ℂ) ^ ((t : ℂ) * I)) := by
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  simp_rw [Complex.cpow_def_of_ne_zero hwc]
  fun_prop
set_option maxHeartbeats 2400000 in
theorem integrable_phases (F : ℝ → ℝ → ℂ) (X w w' : ℝ)
    (hF : Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1))
    (hw : 0 < w) (hw' : 0 < w') :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
      (w : ℂ) ^ ((p.2 : ℂ) * I) *
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => (w : ℂ) ^ ((p.2 : ℂ) * I)) :=
    (continuous_phase w hw).comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ =>
      (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) :=
    (continuous_phase w' hw').comp (continuous_fst.sub continuous_snd)
  have hi := hF.mul_bdd h1.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w p.2 hw).le))
  exact hi.mul_bdd h2.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_phase w' (p.1 - p.2) hw').le))
set_option maxHeartbeats 2400000 in
theorem fitAssembly : ArcsFold.ArcsMJ.FitAssembly := by
  intro hKer ψ0 hψ hsupp Bd hBd j
  obtain ⟨CF, X0, hKerF⟩ := hKer ψ0 hψ hsupp j
  refine ⟨max CF 1, max (Real.exp 1) ((max X0 1) ^ (3 : ℕ)),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _), ?_⟩
  intro x M N lam hx hM hN hlam
  obtain ⟨hΛ, hMNpos, hX⟩ := scale_threshold X0 Bd x M N hBd.le hx hM hN
  obtain ⟨F, hFc, hFd, hFi, hId⟩ := hKerF (Real.log x ^ Bd) (M * N) lam hΛ hX hlam
  refine ⟨hΛ, hMNpos, F, hFc, ?_, hFi, ?_⟩
  · intro v s
    exact (hFd v s).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CF 1) (by positivity)) (by positivity))
  · intro w w' hw hw16 hw' hw16'
    exact ⟨integrable_phases F (M * N) w w' hFi
      (lt_of_lt_of_le (by norm_num) hw) (lt_of_lt_of_le (by norm_num) hw'),
      hId w w' hw hw16 hw' hw16'⟩
end FoldFit810
end
section
namespace FoldFitRoot806
set_option maxHeartbeats 2400000 in
theorem fit_of (hD : ArcsFold.ArcsMJ.KDeriv)
    (hK : ArcsFold.ArcsMJ.KerInvAssembly)
    (hF : ArcsFold.ArcsMJ.FitAssembly) : ArcsFold.ArcsMJ.ArcIntFit := hF (hK hD)
end FoldFitRoot806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldFourier810
set_option maxHeartbeats 2400000 in
theorem hcs_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
set_option maxHeartbeats 2400000 in
theorem integrable_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ∀ k ≤ n, Integrable (iteratedDeriv k f) := by
  intro k hk
  exact (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hc k)
set_option maxHeartbeats 2400000 in
theorem decay2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (u : ℝ) :
    (1 + u ^ 2) * ‖𝓕 f u‖ ≤ (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ :=
  ft_decay hf (integrable_iteratedDeriv hf hc) u
set_option maxHeartbeats 2400000 in
theorem continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf
set_option maxHeartbeats 2400000 in
theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (𝓕 f) ∧
      ∫ u, ‖𝓕 f u‖ ≤ π * ((∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖) := by
  set C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖ with hC
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    have h1 : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1, mul_comm]
    exact decay2 hf hc u
  have hI : Integrable (𝓕 f) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (continuous_fourier_of_integrable hint).aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hI, ?_⟩
  calc ∫ u, ‖𝓕 f u‖ ≤ ∫ u, C * (1 + u ^ 2)⁻¹ :=
        integral_mono hI.norm (integrable_inv_one_add_sq.const_mul C) hb
    _ = π * C := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
set_option maxHeartbeats 2400000 in
theorem ghat_eq (G : ℝ → ℂ) (u : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ v : ℝ, G v * Complex.exp (-((u : ℂ) * v * I)) =
      (2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π)) := by
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp
set_option maxHeartbeats 2400000 in
theorem ghat_inversion {G : ℝ → ℂ} (hc : Continuous G) (hi : Integrable G)
    (hF : Integrable (𝓕 G)) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      G (Real.log y) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 G ξ) *
      Complex.exp (↑(2 * π * (ξ * Real.log y)) * I) with hh
  have key : ∀ u : ℝ, ((2 * π : ℂ)⁻¹ * 𝓕 G (u / (2 * π))) * (y : ℂ) ^ ((u : ℂ) * I) =
      h (u / (2 * π)) := by
    intro u
    simp only [hh]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos h2pi]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) (Real.log y)
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [hh, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ (Real.log y) : ℝ) = ξ * Real.log y := by
    simp [mul_comm]
  rw [e1]
  push_cast
  field_simp
end FoldFourier810
end
section
open Complex Real MeasureTheory
namespace FoldModulation810
noncomputable def osc (μ v : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (μ : ℂ) * (Real.exp v : ℂ))
set_option maxHeartbeats 2400000 in
lemma osc_norm (μ v : ℝ) : ‖osc μ v‖ = 1 := by
  simp [osc, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
set_option maxHeartbeats 2400000 in
lemma osc_smooth (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (osc μ) := by
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (Real.exp v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
  unfold osc
  fun_prop
set_option maxHeartbeats 2400000 in
lemma osc_deriv (μ v : ℝ) : HasDerivAt (osc μ)
    ((2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * osc μ v) v := by
  convert! (((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).cexp) using 1 <;>
    first | rfl | (simp only [osc]; ring)
set_option maxHeartbeats 2400000 in
lemma first_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (μ v : ℝ) :
    deriv (fun v => a v * osc μ v) v =
      (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v := by
  convert! ((ha v).hasDerivAt.mul (osc_deriv μ v)).deriv using 1 <;> ring
set_option maxHeartbeats 2400000 in
lemma second_deriv {a : ℝ → ℂ} (ha : Differentiable ℝ a) (ha' : Differentiable ℝ (deriv a))
    (μ v : ℝ) :
    iteratedDeriv 2 (fun v => a v * osc μ v) v =
      (deriv (deriv a) v +
        (μ : ℂ) * ((2 * Real.pi * I) *
          (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))) +
        (μ : ℂ) ^ (2 : ℕ) * ((2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ))) * osc μ v := by
  have hfirst : deriv (fun v => a v * osc μ v) =
      fun v => (deriv a v + (2 * Real.pi * I * (μ : ℂ)) * (Real.exp v : ℂ) * a v) * osc μ v :=
    funext (first_deriv ha μ)
  have hd := ((ha' v).hasDerivAt.add
    ((((Real.hasDerivAt_exp v).ofReal_comp.const_mul (2 * Real.pi * I * (μ : ℂ))).mul
      (ha v).hasDerivAt))).mul (osc_deriv μ v)
  rw [show iteratedDeriv 2 (fun v => a v * osc μ v) = deriv (deriv (fun v => a v * osc μ v)) by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero], hfirst]
  convert! hd.deriv using 1 <;> (try dsimp only [Pi.mul_apply, Pi.add_apply]) <;> ring
set_option maxHeartbeats 2400000 in
lemma quadratic_norm_bound (a b c : ℂ) (μ : ℝ) :
    ‖a + (μ : ℂ) * b + (μ : ℂ) ^ (2 : ℕ) * c‖ ≤
      (‖a‖ + ‖b‖ + ‖c‖) * (1 + |μ|) ^ 2 := by
  calc
    _ ≤ ‖a‖ + |μ| * ‖b‖ + |μ| ^ 2 * ‖c‖ := by
      have := norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)
      have := norm_add_le a ((μ : ℂ) * b)
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        (norm_add_le (a + (μ : ℂ) * b) ((μ : ℂ) ^ (2 : ℕ) * c)).trans
          (add_le_add (norm_add_le a ((μ : ℂ) * b)) le_rfl)
    _ ≤ _ := by
      have hm : 0 ≤ |μ| := abs_nonneg μ
      have h1 : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith
      have h2 : |μ| ≤ (1 + |μ|) ^ 2 := by nlinarith [sq_nonneg |μ|]
      have h3 : |μ| ^ 2 ≤ (1 + |μ|) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg b),
        mul_le_mul_of_nonneg_left h3 (norm_nonneg c)]
set_option maxHeartbeats 2400000 in
lemma uniform_second_L1 {a : ℝ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hac : HasCompactSupport a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : ℝ,
      (∫ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖) ≤ D * (1 + |μ|) ^ 2 := by
  let b : ℝ → ℂ := fun v => (2 * Real.pi * I) *
    (2 * deriv a v * (Real.exp v : ℂ) + a v * (Real.exp v : ℂ))
  let c : ℝ → ℂ := fun v => (2 * Real.pi * I) ^ (2 : ℕ) * a v * (Real.exp v : ℂ) ^ (2 : ℕ)
  have had : ContDiff ℝ (⊤ : ℕ∞) (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv a)) := (contDiff_infty_iff_deriv.mp had).2
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hbc : HasCompactSupport b := by
    exact ((hac.deriv.mul_left.mul_right).add hac.mul_right).mul_left
  have hcc : HasCompactSupport c := hac.mul_left.mul_right
  have hi0 : Integrable (deriv (deriv a)) := hadd.continuous.integrable_of_hasCompactSupport hac.deriv.deriv
  have hi1 : Integrable b := hb.integrable_of_hasCompactSupport hbc
  have hi2 : Integrable c := hc.integrable_of_hasCompactSupport hcc
  refine ⟨(∫ v, ‖deriv (deriv a) v‖) + (∫ v, ‖b v‖) + (∫ v, ‖c v‖), by positivity, ?_⟩
  intro μ
  have hbound : ∀ v : ℝ, ‖iteratedDeriv 2 (fun v => a v * osc μ v) v‖ ≤
      (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 := by
    intro v
    rw [second_deriv (contDiff_infty_iff_deriv.mp ha).1 (contDiff_infty_iff_deriv.mp had).1,
      norm_mul, osc_norm, mul_one]
    exact quadratic_norm_bound _ _ _ μ
  calc
    _ ≤ ∫ v, (‖deriv (deriv a) v‖ + ‖b v‖ + ‖c v‖) * (1 + |μ|) ^ 2 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
        (((hi0.norm.add hi1.norm).add hi2.norm).mul_const _) (Filter.Eventually.of_forall hbound)
    _ = _ := by
      have he0 := integral_add hi0.norm hi1.norm
      have he1 := integral_add (hi0.norm.add hi1.norm) hi2.norm
      dsimp only [Pi.add_apply] at he0 he1
      rw [integral_mul_const, he1, he0]
end FoldModulation810
end
section
open Complex Real MeasureTheory FourierTransform
namespace FoldGHat810
set_option maxHeartbeats 2400000 in
lemma cutoff_compact {η : ℝ → ℝ} (hs : ∀ y, (y < 1 ∨ 4 < y) → η y = 0) :
    HasCompactSupport (fun v : ℝ => (Real.exp v * η (Real.exp v) : ℝ)) := by
  apply IsCompact.of_isClosed_subset (s := Set.Icc 0 (Real.log 4)) isCompact_Icc isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro v hv
  have hn : η (Real.exp v) ≠ 0 := fun h => hv (by simp [h])
  have hlow : 1 ≤ Real.exp v := le_of_not_gt (fun h => hn (hs _ (Or.inl h)))
  have hhi : Real.exp v ≤ 4 := le_of_not_gt (fun h => hn (hs _ (Or.inr h)))
  constructor
  · simpa using Real.log_le_log (by norm_num : (0 : ℝ) < 1) hlow
  · simpa using Real.log_le_log (Real.exp_pos v) hhi
set_option maxHeartbeats 2400000 in
lemma gh_integrable {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    Integrable (fun u : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))) := by
  exact (hF.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul _
set_option maxHeartbeats 2400000 in
lemma gh_L1 {G : ℝ → ℂ} (hF : Integrable (𝓕 G)) :
    (∫ u : ℝ, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) =
      ∫ u : ℝ, ‖𝓕 G u‖ := by
  simp_rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [integral_const_mul, Measure.integral_comp_div (fun u => ‖𝓕 G u‖) (2 * Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  simp only [smul_eq_mul]
  field_simp
set_option maxHeartbeats 2400000 in
theorem ghat : ArcsFold.ArcsMJ.GHat := by
  intro η hη hs
  let a : ℝ → ℂ := fun v => (Real.exp v * η (Real.exp v) : ℝ)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul (hη.comp Real.contDiff_exp))
  have hac : HasCompactSupport a := (cutoff_compact hs).comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hac
  obtain ⟨D, hD, hDbound⟩ := FoldModulation810.uniform_second_L1 ha hac
  let A : ℝ := ∫ v, ‖a v‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Cg : ℝ := 1 + Real.pi * (A + (4 * Real.pi ^ 2)⁻¹ * D)
  have hCg : 0 < Cg := by dsimp [Cg]; positivity
  refine ⟨Cg, hCg, ?_⟩
  intro μ
  dsimp only
  let G : ℝ → ℂ := fun v => a v * FoldModulation810.osc μ v
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := ha.mul (FoldModulation810.osc_smooth μ)
  have hGc : HasCompactSupport G := hac.mul_right
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hG2 : ContDiff ℝ 2 G := hG.of_le (by simpa using finite_le_infty 2)
  obtain ⟨hF, hFbound⟩ := FoldFourier810.integrable_fourier_C2 hG2 hGc
  let gh : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))
  have hghi : Integrable gh := gh_integrable hF
  have hGnorm : ∀ v, ‖G v‖ = ‖a v‖ := by
    intro v
    simp only [G, norm_mul, FoldModulation810.osc_norm, mul_one]
  have hGB : (∫ v, ‖G v‖) = A := by simp_rw [hGnorm]; rfl
  have hformula : ∀ v, G v =
      (Real.exp v * η (Real.exp v) : ℝ) *
        Complex.exp (2 * Real.pi * I * ((μ * Real.exp v : ℝ) : ℂ)) := by
    intro v
    dsimp [G, a, FoldModulation810.osc]
    push_cast
    congr 2 <;> ring
  refine ⟨gh, ?_, hghi, ?_, ?_⟩
  · intro u
    have hi : Integrable (fun v : ℝ => G v * Complex.exp (-I * (u : ℂ) * (v : ℂ))) := by
      refine hGi.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall (fun v => ?_))
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    refine ⟨by simpa only [hformula] using hi, ?_⟩
    dsimp [gh]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← FoldFourier810.ghat_eq G u]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with v
    rw [hformula]
    push_cast
    congr 2 <;> ring
  · change (∫ u, ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 G (u / (2 * Real.pi))‖) ≤ _
    rw [gh_L1 hF]
    have hQ : 1 ≤ (1 + |μ|) ^ 2 := by nlinarith [abs_nonneg μ]
    have hb := hDbound μ
    calc
      _ ≤ Real.pi * ((∫ v, ‖G v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 G v‖) := hFbound
      _ ≤ Cg * (1 + |μ|) ^ 2 := by
        rw [hGB]
        have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (4 * Real.pi ^ 2)⁻¹ by positivity)
        have hmulA := mul_le_mul_of_nonneg_left hQ hA
        have hpi : 0 < Real.pi := Real.pi_pos
        dsimp [Cg]
        nlinarith
  · intro y hy
    have hcphase : Continuous (fun u : ℝ => (y : ℂ) ^ ((u : ℂ) * I)) := by
      simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne' : (y : ℂ) ≠ 0)]
      fun_prop
    refine ⟨hghi.mul_bdd (c := 1) hcphase.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_)), ?_⟩
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp
    · rw [show (∫ u : ℝ, gh u * (y : ℂ) ^ ((u : ℂ) * I)) = G (Real.log y) from
          by simpa only [gh, Complex.ofReal_mul, Complex.ofReal_ofNat] using
            FoldFourier810.ghat_inversion hG.continuous hGi hF hy, hformula, Real.exp_log hy]
end FoldGHat810
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
noncomputable def angular (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * 𝓕 f (u / (2 * π))
set_option maxHeartbeats 2400000 in
theorem angular_eq (f : ℝ → ℂ) (u : ℝ) :
    angular f u = (2 * π : ℂ)⁻¹ *
      ∫ x : ℝ, f x * Complex.exp (-((u : ℂ) * x * I)) := by
  unfold angular
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp
set_option maxHeartbeats 2400000 in
theorem continuous_fourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by simp <;> fun_prop) hf
set_option maxHeartbeats 2400000 in
theorem angular_inversion {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕 f)) (x : ℝ) :
    ∫ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) = f x := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  set h : ℝ → ℂ := fun ξ => ((2 * π : ℂ)⁻¹ * 𝓕 f ξ) *
    Complex.exp (↑(2 * π * (ξ * x)) * I)
  have key : ∀ u : ℝ, angular f u * Complex.exp ((u : ℂ) * x * I) =
      h (u / (2 * π)) := by
    intro u
    dsimp [angular, h]
    congr 2
    push_cast
    field_simp
  simp_rw [key]
  rw [Measure.integral_comp_div h (2 * π), abs_of_pos hp]
  have hinv := congrFun (Continuous.fourierInv_fourier_eq hc hi hF) x
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv, ← integral_smul]
  congr 1; ext ξ
  simp only [h, smul_eq_mul, Complex.real_smul]
  have e1 : (inner ℝ ξ x : ℝ) = ξ * x := by simp [mul_comm]
  rw [e1]
  push_cast
  field_simp
set_option maxHeartbeats 2400000 in
theorem hcs_iteratedDeriv {f : ℝ → ℂ} (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hc
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
set_option maxHeartbeats 2400000 in
theorem integrable_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) : ∀ k ≤ n, Integrable (iteratedDeriv k f) := by
  intro k hk
  exact (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hc k)
set_option maxHeartbeats 2400000 in
theorem integrable_fourier_C2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : Integrable (𝓕 f) := by
  let C := (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖
  have hb : ∀ u : ℝ, ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + u ^ 2), mul_comm]
    exact ft_decay hf (integrable_iteratedDeriv hf hc) u
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_fourier (hf.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
set_option maxHeartbeats 2400000 in
theorem two_inversions (K : ℝ → ℝ → ℂ)
    (hKc : ∀ q, Continuous (fun z => K z q))
    (hKi : ∀ q, Integrable (fun z => K z q))
    (hKF : ∀ q, Integrable (𝓕 (fun z => K z q)))
    (hAc : ∀ s, Continuous (fun q => angular (fun z => K z q) s))
    (hAi : ∀ s, Integrable (fun q => angular (fun z => K z q) s))
    (hAF : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s)))
    (z q : ℝ) :
    K z q = ∫ s : ℝ, ∫ v : ℝ,
      angular (fun q' => angular (fun z' => K z' q') s) v *
        Complex.exp ((v : ℂ) * q * I) * Complex.exp ((s : ℂ) * z * I) := by
  rw [← angular_inversion (hKc q) (hKi q) (hKF q) z]
  congr 1; ext s
  rw [integral_mul_const]
  congr 1
  exact (angular_inversion (hAc s) (hAi s) (hAF s) q).symm
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
set_option maxHeartbeats 2400000 in
theorem cpow_imaginary {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (w : ℂ) ^ ((t : ℂ) * I) = Complex.exp ((t : ℂ) * Real.log w * I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'), ← Complex.ofReal_log hw.le]
  congr 1
  ring
set_option maxHeartbeats 2400000 in
theorem frozen_phase {X w w' : ℝ} (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w')
    (s t : ℝ) :
    Complex.exp (((t / X : ℝ) : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) =
      (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [cpow_imaginary hw, cpow_imaginary hw', ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX]
  <;> ring
set_option maxHeartbeats 2400000 in
theorem scaled_iterated_inverse (F : ℝ → ℝ → ℂ) {X w w' : ℝ}
    (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w') :
    (X : ℂ)⁻¹ * (∫ s : ℝ, ∫ t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) =
      ∫ s : ℝ, ∫ v : ℝ, F v s *
        Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
        Complex.exp ((s : ℂ) * Real.log w' * I) := by
  let H : ℝ → ℝ → ℂ := fun s v => F v s *
    Complex.exp ((v : ℂ) * (X * (Real.log w - Real.log w') : ℝ) * I) *
    Complex.exp ((s : ℂ) * Real.log w' * I)
  have hp : ∀ s t : ℝ,
      F (t / X) s * (w : ℂ) ^ ((t : ℂ) * I) *
        (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      H s (t / X) := by
    intro s t
    simpa only [H, mul_assoc] using
      congrArg (fun a : ℂ => F (t / X) s * a) (frozen_phase hX.ne' hw hw' s t).symm
  simp_rw [hp]
  simp only [Measure.integral_comp_div, abs_of_pos hX, Complex.real_smul]
  rw [integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hX.ne'), one_mul]
noncomputable def kernel (φ ψ : ℝ → ℝ) (X lam z q : ℝ) : ℂ :=
  (φ (Real.exp z) * φ (Real.exp (z + q / X)) : ℝ) *
    (ψ (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) *
    Complex.exp (2 * Real.pi * I *
      ((lam * (X * Real.exp z * (Real.exp (q / X) - 1)) : ℝ) : ℂ))
set_option maxHeartbeats 2400000 in
theorem kernel_at_logs (φ ψ : ℝ → ℝ) {X w w' : ℝ} (lam : ℝ)
    (hX : X ≠ 0) (hw : 0 < w) (hw' : 0 < w') (hφw : φ w = 1) (hφw' : φ w' = 1) :
    kernel φ ψ X lam (Real.log w') (X * (Real.log w - Real.log w')) =
      (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) := by
  have hq : X * (Real.log w - Real.log w') / X = Real.log w - Real.log w' := by
    field_simp
  have hz : Real.log w' + (Real.log w - Real.log w') = Real.log w := by ring
  have hu : X * Real.exp (Real.log w') *
      (Real.exp (X * (Real.log w - Real.log w') / X) - 1) = X * (w - w') := by
    rw [hq, Real.exp_sub, Real.exp_log hw, Real.exp_log hw']
    field_simp
    <;> ring
  simp only [kernel, hq, hz, Real.exp_log hw, Real.exp_log hw', hφw, hφw',
    one_mul, mul_one]
  have hu' : X * w' * (Real.exp (Real.log w - Real.log w') - 1) = X * (w - w') := by
    simpa only [hq, Real.exp_log hw'] using hu
  rw [hu']
  simp
set_option maxHeartbeats 2400000 in
theorem kernel_inversion_frozen (φ ψ : ℝ → ℝ) (F : ℝ → ℝ → ℂ)
    {X w w' : ℝ} (lam : ℝ) (hX : 0 < X) (hw : 0 < w) (hw' : 0 < w')
    (hφw : φ w = 1) (hφw' : φ w' = 1)
    (hinv : ∀ z q : ℝ, kernel φ ψ X lam z q =
      ∫ s : ℝ, ∫ v : ℝ, F v s * Complex.exp ((v : ℂ) * q * I) *
        Complex.exp ((s : ℂ) * z * I)) :
    (ψ (X * (w - w')) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * (X * (w - w')) : ℝ) : ℂ)) =
      (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, F (t / X) s *
        (w : ℂ) ^ ((t : ℂ) * I) * (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I) := by
  rw [scaled_iterated_inverse F hX hw hw']
  rw [← hinv, kernel_at_logs φ ψ lam hX.ne' hw hw' hφw hφw']
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
set_option maxHeartbeats 2400000 in
theorem product_weight_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    (1 + x) ^ j * (1 + y) ^ j ≤
      4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) := by
  let m := max 1 (max x y)
  have hm : 1 ≤ m := le_max_left _ _
  have hxm : x ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hym : y ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmn : 0 ≤ m := le_trans zero_le_one hm
  have h1 : (1 + x) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h2 : (1 + y) ^ j ≤ (2 * m) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have h3 : m ^ (2 * j) ≤ 1 + x ^ (2 * j) + y ^ (2 * j) := by
    rcases le_total x y with hxy | hyx
    · by_cases h : 1 ≤ y
      · simp only [m, max_eq_right hxy, max_eq_right h]
        linarith [pow_nonneg hx (2 * j)]
      · have hy1 : y ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_right hxy, max_eq_left hy1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
    · by_cases h : 1 ≤ x
      · simp only [m, max_eq_left hyx, max_eq_right h]
        linarith [pow_nonneg hy (2 * j)]
      · have hx1 : x ≤ 1 := le_of_not_ge h
        simp only [m, max_eq_left hyx, max_eq_left hx1, one_pow]
        linarith [pow_nonneg hx (2 * j), pow_nonneg hy (2 * j)]
  calc
    (1 + x) ^ j * (1 + y) ^ j ≤ (2 * m) ^ j * (2 * m) ^ j :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 4 ^ j * m ^ (2 * j) := by
      rw [← mul_pow]
      have he : (2 * m) * (2 * m) = 4 * m ^ 2 := by ring
      rw [he, mul_pow, ← pow_mul]
    _ ≤ 4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
set_option maxHeartbeats 2400000 in
theorem product_decay_of_pure {a C x y : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) (h0 : a ≤ C)
    (h1 : x ^ (2 * j) * a ≤ C) (h2 : y ^ (2 * j) * a ≤ C) :
    a ≤ (3 * 4 ^ j * C) * (1 + x) ^ (-(j : ℝ)) * (1 + y) ^ (-(j : ℝ)) := by
  have hp : 0 < (1 + x) ^ j * (1 + y) ^ j := by positivity
  have hb : ((1 + x) ^ j * (1 + y) ^ j) * a ≤ 3 * 4 ^ j * C := by
    calc
      _ ≤ (4 ^ j * (1 + x ^ (2 * j) + y ^ (2 * j))) * a :=
        mul_le_mul_of_nonneg_right (product_weight_le hx hy j) ha
      _ = 4 ^ j * (a + x ^ (2 * j) * a + y ^ (2 * j) * a) := by ring
      _ ≤ 4 ^ j * (C + C + C) := by gcongr
      _ = 3 * 4 ^ j * C := by ring
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + x), Real.rpow_natCast,
    Real.rpow_neg (by positivity : 0 ≤ 1 + y), Real.rpow_natCast]
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp]
  simpa only [mul_comm] using hb
set_option maxHeartbeats 2400000 in
theorem inv_square_weight_le (x : ℝ) :
    (1 + |x|) ^ (-(2 : ℝ)) ≤ (1 + x ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + |x|), Real.rpow_two]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  nlinarith [abs_nonneg x, sq_abs x]
set_option maxHeartbeats 2400000 in
theorem integrable_scaled_weight {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 + |x| / a) ^ (-(2 : ℝ))) := by
  have hi : Integrable (fun x : ℝ => (1 + (x / a) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div ha.ne'
  apply hi.mono'
  · have hc : Continuous (fun x : ℝ => 1 + |x| / a) := by fun_prop
    exact (hc.rpow_const (fun x => Or.inl (by positivity))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [abs_div, abs_of_pos ha] using inv_square_weight_le (x / a)
set_option maxHeartbeats 2400000 in
theorem integrable_of_pure_square {f : ℝ → ℂ} {C Λ : ℝ}
    (hc : Continuous f) (hΛ : 0 < Λ) (h0 : ∀ v : ℝ, ‖f v‖ ≤ C)
    (h2 : ∀ v : ℝ, (|v| / Λ) ^ 2 * ‖f v‖ ≤ C) : Integrable f := by
  have hi : Integrable (fun v : ℝ => (1 + (v / Λ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hΛ.ne'
  apply (hi.const_mul (2 * C)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + (v / Λ) ^ 2)]
  have hs : (|v| / Λ) ^ 2 = (v / Λ) ^ 2 := by simp only [div_pow, sq_abs]
  have hv := h2 v
  rw [hs] at hv
  nlinarith [h0 v]
set_option maxHeartbeats 2400000 in
theorem integrable_rescaled_of_decay (F : ℝ → ℝ → ℂ) {C Λ X : ℝ}
    (hF : Continuous (Function.uncurry F)) (hΛ : 0 < Λ) (hX : 0 < X)
    (hb : ∀ v s : ℝ, ‖F v s‖ ≤
      C * (1 + |v| / Λ) ^ (-(2 : ℝ)) * (1 + |s| / Λ) ^ (-(2 : ℝ))) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1) := by
  have h1 := integrable_scaled_weight hΛ
  have h2 : Integrable (fun t : ℝ => (1 + |t / X| / Λ) ^ (-(2 : ℝ))) :=
    h1.comp_div hX.ne'
  have hprod := (h1.mul_prod h2).const_mul C
  apply hprod.mono'
  · exact (hF.comp ((continuous_snd.div_const X).prodMk continuous_fst)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    calc
      ‖F (p.2 / X) p.1‖ ≤
          C * (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.1| / Λ) ^ (-(2 : ℝ)) := hb _ _
      _ = C * ((1 + |p.1| / Λ) ^ (-(2 : ℝ)) *
            (1 + |p.2 / X| / Λ) ^ (-(2 : ℝ))) := by ring
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform Set
namespace FoldKer792806
noncomputable def doubleAngular (K : ℝ → ℝ → ℂ) (v s : ℝ) : ℂ :=
  angular (fun q => angular (fun z => K z q) s) v
set_option maxHeartbeats 2400000 in
theorem continuous_angular_family (H : ℝ → ℝ → ℂ)
    (hH : Continuous (Function.uncurry H)) {a b : ℝ}
    (hzero : ∀ p x : ℝ, x ∉ Icc a b → H p x = 0) :
    Continuous (fun p : ℝ × ℝ => angular (H p.2) p.1) := by
  let f : (ℝ × ℝ) → ℝ → ℂ := fun p x =>
    H p.2 x * Complex.exp (-((p.1 : ℂ) * x * I))
  have hfc : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => H p.1.2 p.2) :=
      hH.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2)) from by fun_prop)
    exact hc.mul (by fun_prop)
  have hc := continuous_parametric_integral_of_continuous (μ := volume) hfc
    (isCompact_Icc : IsCompact (Icc a b))
  have he : (fun p : ℝ × ℝ => angular (H p.2) p.1) =
      fun p => (2 * π : ℂ)⁻¹ * ∫ x in Icc a b, f p x := by
    ext p
    rw [angular_eq]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [f, hzero p.2 x hx])).symm
  rw [he]
  exact continuous_const.mul hc
set_option maxHeartbeats 2400000 in
theorem partial_angular_zero (K : ℝ → ℝ → ℂ) {c d s q : ℝ}
    (hzero : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hq : q ∉ Icc c d) :
    angular (fun z => K z q) s = 0 := by
  simp [angular_eq, hzero _ _ hq]
set_option maxHeartbeats 2400000 in
theorem continuous_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b : ℝ}
    (hzero : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0) :
    Continuous (fun p : ℝ × ℝ => angular (fun z => K z p.2) p.1) := by
  exact continuous_angular_family (fun q z => K z q)
    (hK.comp continuous_swap) (fun q z hz => hzero z q hz)
set_option maxHeartbeats 2400000 in
theorem continuous_doubleAngular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) :
    Continuous (Function.uncurry (doubleAngular K)) := by
  have hc := continuous_partial_angular K hK hz
  exact continuous_angular_family (fun s q => angular (fun z => K z q) s) hc
    (fun s q h => partial_angular_zero K hq h)
set_option maxHeartbeats 2400000 in
theorem integrable_partial_angular (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) {a b c d : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (s : ℝ) :
    Integrable (fun q => angular (fun z => K z q) s) := by
  have hc := (continuous_partial_angular K hK hz).comp
    ((continuous_const (y := s)).prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc c d))
  intro q h
  exact partial_angular_zero K hq h
set_option maxHeartbeats 2400000 in
theorem integrable_fourier_of_angular {f : ℝ → ℂ} (hf : Integrable (angular f)) :
    Integrable (𝓕 f) := by
  have hc : IsUnit (2 * π : ℂ)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (by
    exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)))
  have hi := (integrable_const_mul_iff hc (fun u : ℝ => 𝓕 f (u / (2 * π)))).mp hf
  exact (integrable_comp_div_iff (𝓕 f) (by positivity : (2 * π : ℝ) ≠ 0)).mp hi
structure SliceData (K : ℝ → ℝ → ℂ) : Prop where
  continuous_K : ∀ q, Continuous (fun z => K z q)
  integrable_K : ∀ q, Integrable (fun z => K z q)
  integrable_fourier_K : ∀ q, Integrable (𝓕 (fun z => K z q))
  continuous_A : ∀ s, Continuous (fun q => angular (fun z => K z q) s)
  integrable_A : ∀ s, Integrable (fun q => angular (fun z => K z q) s)
  integrable_fourier_A : ∀ s, Integrable (𝓕 (fun q => angular (fun z => K z q) s))
set_option maxHeartbeats 2400000 in
theorem sliceData_of_moments (K : ℝ → ℝ → ℂ)
    (hKs : ContDiff ℝ 2 (Function.uncurry K)) {a b c d Λ C : ℝ}
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0) (hΛ : 0 < Λ)
    (hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ C ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ C) :
    SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) := by
  have hK := hKs.continuous
  have hA := continuous_partial_angular K hK hz
  have hF := continuous_doubleAngular K hK hz hq
  have hcs : ∀ q : ℝ, HasCompactSupport (fun z => K z q) := by
    intro q
    exact HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc a b)) (fun z h => hz z q h)
  refine ⟨?_, hF⟩
  constructor
  · intro q
    exact hK.comp (continuous_id.prodMk (continuous_const (y := q)))
  · intro q
    exact (hK.comp (continuous_id.prodMk (continuous_const (y := q)))).integrable_of_hasCompactSupport
      (hcs q)
  · intro q
    exact integrable_fourier_C2 (hKs.comp (contDiff_id.prodMk (contDiff_const (c := q)))) (hcs q)
  · intro s
    have hp : Continuous (fun q : ℝ => (s, q)) := by fun_prop
    have hh := hA.comp hp
    exact hh
  · intro s
    exact integrable_partial_angular K hK hz hq s
  · intro s
    apply integrable_fourier_of_angular
    have hp : Continuous (fun v : ℝ => (v, s)) := by fun_prop
    have hh := hF.comp hp
    apply integrable_of_pure_square hh hΛ
    · intro v
      exact (hm v s).1
    · intro v
      exact (hm v s).2
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform Set
namespace FoldKer792806
set_option maxHeartbeats 2400000 in
theorem log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ 2 * (b - a) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hlog : 0 ≤ Real.log b - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log hap hab)
  have h := Real.log_le_sub_one_of_pos (div_pos hbp hap)
  rw [Real.log_div hbp.ne' hap.ne'] at h
  have hh : a * (Real.log b - Real.log a) ≤ b - a := by
    calc
      _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h hap.le
      _ = b - a := by field_simp
  nlinarith
set_option maxHeartbeats 2400000 in
theorem abs_log_sub_le_twice {a b : ℝ} (ha : (1 / 2 : ℝ) ≤ a)
    (hb : (1 / 2 : ℝ) ≤ b) :
    |Real.log b - Real.log a| ≤ 2 * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact log_sub_le_twice ha hb hab
  · rw [abs_sub_comm (Real.log b), abs_sub_comm b]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact log_sub_le_twice hb ha hba
set_option maxHeartbeats 2400000 in
theorem kernel_continuous (φ ψ : ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (X lam : ℝ) : Continuous (Function.uncurry (kernel φ ψ X lam)) := by
  unfold kernel Function.uncurry
  fun_prop
set_option maxHeartbeats 2400000 in
theorem kernel_smooth (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (X lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel φ ψ X lam)) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      φ (Real.exp p.1) * φ (Real.exp (p.1 + p.2 / X))) := by fun_prop
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      X * Real.exp p.1 * (Real.exp (p.2 / X) - 1)) := by fun_prop
  have haC := Complex.ofRealCLM.contDiff.comp ha
  have hψC := Complex.ofRealCLM.contDiff.comp (hψ.comp hu)
  have huC := Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := lam)).mul hu)
  exact (haC.mul hψC).mul (((contDiff_const (c := (2 * π * I : ℂ))).mul huC).cexp)
set_option maxHeartbeats 2400000 in
theorem kernel_support_bound (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam z q : ℝ} (hX : 0 < X)
    (hψ : ∀ u : ℝ, R < |u| → ψ u = 0)
    (hk : kernel φ ψ X lam z q ≠ 0) :
    Real.log (1 / 2) ≤ z ∧ z ≤ Real.log 32 ∧ |q| ≤ 2 * R := by
  let a := Real.exp z
  let b := Real.exp (z + q / X)
  let u := X * Real.exp z * (Real.exp (q / X) - 1)
  have hφa : φ a ≠ 0 := by
    intro h
    apply hk
    simp [kernel, a] at h ⊢
    rw [h]
    simp
  have hφb : φ b ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [b] at h
    rw [h]
    simp
  have hψu : ψ u ≠ 0 := by
    intro h
    apply hk
    simp only [kernel]
    simp only [u] at h
    rw [h]
    simp
  have hal : (1 / 2 : ℝ) ≤ a := le_of_not_gt (fun h => hφa (hφ a (Or.inl h)))
  have hau : a ≤ 32 := le_of_not_gt (fun h => hφa (hφ a (Or.inr h)))
  have hbl : (1 / 2 : ℝ) ≤ b := le_of_not_gt (fun h => hφb (hφ b (Or.inl h)))
  have hur : |u| ≤ R := le_of_not_gt (fun h => hψu (hψ u h))
  have hla : Real.log a = z := Real.log_exp z
  have hlb : Real.log b = z + q / X := Real.log_exp _
  have hu : u = X * (b - a) := by dsimp [u, b, a]; rw [Real.exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hla]
    exact Real.log_le_log (by norm_num) hal
  · rw [← hla]
    exact Real.log_le_log (Real.exp_pos z) hau
  · have hlog := abs_log_sub_le_twice hal hbl
    rw [hla, hlb] at hlog
    have hsub : z + q / X - z = q / X := by ring
    rw [hsub, abs_div, abs_of_pos hX] at hlog
    have hq : |q| ≤ 2 * |u| := by
      rw [hu, abs_mul, abs_of_pos hX]
      have ht := (div_le_iff₀ hX).mp hlog
      nlinarith
    linarith
set_option maxHeartbeats 2400000 in
theorem kernel_hasCompactSupport (φ ψ : ℝ → ℝ)
    (hφ : ∀ y : ℝ, (y < (1 / 2 : ℝ) ∨ 32 < y) → φ y = 0)
    {R X lam : ℝ} (hX : 0 < X) (hψ : ∀ u : ℝ, R < |u| → ψ u = 0) :
    HasCompactSupport (Function.uncurry (kernel φ ψ X lam)) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc :
    IsCompact (Set.Icc (-2 * R) (2 * R))))
  intro p hp
  by_contra hn
  obtain ⟨hzl, hzu, hq⟩ := kernel_support_bound φ ψ hφ hX hψ hn
  apply hp
  refine ⟨⟨hzl, hzu⟩, ?_⟩
  simpa only [neg_mul, Set.mem_Icc] using abs_le.mp hq
set_option maxHeartbeats 2400000 in
theorem compact_support_radius {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, R < |u| → ψ u = 0 := by
  obtain ⟨R, hR, hb⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, ?_⟩
  intro u hu
  by_contra h
  have := hb u (subset_tsupport ψ h)
  rw [Real.norm_eq_abs] at this
  linarith
noncomputable def cutoffBump : ContDiffBump (17 / 2 : ℝ) :=
  ⟨15 / 2, 8, by norm_num, by norm_num⟩
set_option maxHeartbeats 2400000 in
theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) (cutoffBump : ℝ → ℝ) :=
  cutoffBump.contDiff
set_option maxHeartbeats 2400000 in
theorem cutoff_compact : HasCompactSupport (cutoffBump : ℝ → ℝ) :=
  cutoffBump.hasCompactSupport
set_option maxHeartbeats 2400000 in
theorem cutoff_one (w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ 16) : cutoffBump w = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  change |w - 17 / 2| ≤ 15 / 2
  rw [abs_le]
  constructor <;> linarith
set_option maxHeartbeats 2400000 in
theorem cutoff_zero (y : ℝ) (hy : y < (1 / 2 : ℝ) ∨ 32 < y) : cutoffBump y = 0 := by
  apply cutoffBump.zero_of_le_dist
  change 8 ≤ |y - 17 / 2|
  rcases hy with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
def UniformKernelData : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ (φ : ℝ → ℝ) (X0 : ℝ) (D : ℕ → ℝ),
      (∀ w : ℝ, 1 ≤ w → w ≤ 16 → φ w = 1) ∧ 1 ≤ X0 ∧
      ∀ Λ X lam : ℝ, 1 ≤ Λ → X0 ≤ X → |lam| ≤ Λ →
        let K := kernel φ ψ X lam
        SliceData K ∧ Continuous (Function.uncurry (doubleAngular K)) ∧
          ∀ (n : ℕ) (v s : ℝ),
            ‖doubleAngular K v s‖ ≤ D n ∧
            (|v| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n ∧
            (|s| / Λ) ^ n * ‖doubleAngular K v s‖ ≤ D n
set_option maxHeartbeats 2400000 in
theorem kerInv_of_uniformData (h : UniformKernelData) : ArcsFold.ArcsMJ.KerInv := by
  intro ψ hψ hc j
  obtain ⟨φ, X0, D, hφ, hX0, hdata⟩ := h ψ hψ hc
  refine ⟨3 * 4 ^ j * D (2 * j), X0, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  obtain ⟨hslice, hcont, hmom⟩ := hdata Λ X lam hΛ hX hlam
  let K := kernel φ ψ X lam
  let F := doubleAngular K
  have hdecay : ∀ (k : ℕ) (v s : ℝ), ‖F v s‖ ≤
      (3 * 4 ^ k * D (2 * k)) * (1 + |v| / Λ) ^ (-(k : ℝ)) *
        (1 + |s| / Λ) ^ (-(k : ℝ)) := by
    intro k v s
    obtain ⟨h0, hv, hs⟩ := hmom (2 * k) v s
    exact product_decay_of_pure (norm_nonneg _) (by positivity) (by positivity) k h0 hv hs
  refine ⟨F, hcont, hdecay j, ?_, ?_⟩
  · exact integrable_rescaled_of_decay F hcont hΛp hXp (hdecay 2)
  · intro w w' hw hw16 hw' hw'16
    apply kernel_inversion_frozen φ ψ F lam hXp (by linarith) (by linarith)
      (hφ w hw hw16) (hφ w' hw' hw'16)
    intro z q
    exact two_inversions K hslice.continuous_K hslice.integrable_K
      hslice.integrable_fourier_K hslice.continuous_A hslice.integrable_A
      hslice.integrable_fourier_A z q
def UniformMoments : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ D : ℕ → ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      let F := doubleAngular (kernel (cutoffBump : ℝ → ℝ) ψ X lam)
      ∀ (n : ℕ) (v s : ℝ),
        ‖F v s‖ ≤ D n ∧ (|v| / Λ) ^ n * ‖F v s‖ ≤ D n ∧
          (|s| / Λ) ^ n * ‖F v s‖ ≤ D n
set_option maxHeartbeats 2400000 in
theorem uniformData_of_moments (h : UniformMoments) : UniformKernelData := by
  intro ψ hψ hcψ
  obtain ⟨D, hD⟩ := h ψ hψ hcψ
  obtain ⟨R, hR, hψzero⟩ := compact_support_radius hcψ
  refine ⟨(cutoffBump : ℝ → ℝ), 1, D, cutoff_one, le_rfl, ?_⟩
  intro Λ X lam hΛ hX hlam
  have hXp : 0 < X := by linarith
  have hΛp : 0 < Λ := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hK : Continuous (Function.uncurry K) :=
    kernel_continuous _ ψ cutoff_smooth.continuous hψ.continuous X lam
  have hz : ∀ z q : ℝ, z ∉ Set.Icc (Real.log (1 / 2)) (Real.log 32) → K z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl, hu, _⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψzero hn
    exact hz ⟨hl, hu⟩
  have hq : ∀ z q : ℝ, q ∉ Set.Icc (-(2 * R)) (2 * R) → K z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψzero hn).2.2
    exact hq (abs_le.mp hb)
  have hKs : ContDiff ℝ 2 (Function.uncurry K) :=
    (kernel_smooth _ ψ cutoff_smooth hψ X lam).of_le (by simpa using finite_le_infty 2)
  have hm : ∀ v s : ℝ, ‖doubleAngular K v s‖ ≤ D 2 ∧
      (|v| / Λ) ^ 2 * ‖doubleAngular K v s‖ ≤ D 2 := by
    intro v s
    exact ⟨(hD Λ X lam hΛ hX hlam 2 v s).1, (hD Λ X lam hΛ hX hlam 2 v s).2.1⟩
  obtain ⟨hslice, hF⟩ := sliceData_of_moments K hKs hz hq hΛp hm
  exact ⟨hslice, hF, hD Λ X lam hΛ hX hlam⟩
set_option maxHeartbeats 2400000 in
theorem kerInv_of_uniformMoments (h : UniformMoments) : ArcsFold.ArcsMJ.KerInv :=
  kerInv_of_uniformData (uniformData_of_moments h)
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
set_option maxHeartbeats 2400000 in
theorem doubleAngular_eq (K : ℝ → ℝ → ℂ) (v s : ℝ) :
    doubleAngular K v s = (2 * π : ℂ)⁻¹ * (2 * π : ℂ)⁻¹ *
      ∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := by
  unfold doubleAngular
  rw [angular_eq]
  have hp : ∀ q : ℝ,
      angular (fun z => K z q) s * Complex.exp (-((v : ℂ) * q * I)) =
      (2 * π : ℂ)⁻¹ * ∫ z : ℝ,
        K z q * Complex.exp (-((s : ℂ) * z * I)) *
          Complex.exp (-((v : ℂ) * q * I)) := by
    intro q
    rw [angular_eq, integral_mul_const]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  ring
set_option maxHeartbeats 2400000 in
theorem doubleAngular_swap (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) (hcK : HasCompactSupport (Function.uncurry K))
    (v s : ℝ) :
    doubleAngular K v s = doubleAngular (fun q z => K z q) s v := by
  let f : ℝ → ℝ → ℂ := fun z q =>
    K z q * Complex.exp (-((s : ℂ) * z * I)) * Complex.exp (-((v : ℂ) * q * I))
  have hfc : Continuous (Function.uncurry f) := by
    exact (hK.mul (by fun_prop)).mul (by fun_prop)
  have hfcs : HasCompactSupport (Function.uncurry f) :=
    (hcK.mul_right).mul_right
  have hs := integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) hfc hfcs
  rw [doubleAngular_eq, doubleAngular_eq]
  congr 1
  calc
    (∫ q : ℝ, ∫ z : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I))) =
      ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((s : ℂ) * z * I)) *
        Complex.exp (-((v : ℂ) * q * I)) := hs.symm
    _ = ∫ z : ℝ, ∫ q : ℝ, K z q * Complex.exp (-((v : ℂ) * q * I)) *
        Complex.exp (-((s : ℂ) * z * I)) := by
      congr 1; ext z
      congr 1; ext q
      ring
end FoldKer792806
end
section
open MeasureTheory Complex Real FourierTransform
namespace FoldKer792806
set_option maxHeartbeats 2400000 in
theorem angular_moment_le {f : ℝ → ℂ} (n : ℕ) (hf : ContDiff ℝ n f)
    (hc : HasCompactSupport f) (v : ℝ) :
    |v| ^ n * ‖angular f v‖ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have hpc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm : (2 * π * I : ℂ) * ((v / (2 * π) : ℝ) : ℂ) = (v : ℂ) * I := by
    push_cast
    field_simp
    <;> ring
  have hd := congrFun (Real.fourier_iteratedDeriv (N := (n : ℕ∞)) hf
    (fun k hk => integrable_iteratedDeriv hf hc k (by exact_mod_cast hk)) (by rfl))
      (v / (2 * π))
  have hn : ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ =
      |v| ^ n * ‖𝓕 f (v / (2 * π))‖ := by
    rw [hd, norm_smul, norm_pow, hm]
    simp
  have ha : ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 f (v / (2 * π))‖ := by
    unfold angular
    rw [norm_mul, norm_inv]
    congr 2
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.norm_of_nonneg hp.le
  calc
    |v| ^ n * ‖angular f v‖ = (2 * π)⁻¹ * ‖𝓕 (iteratedDeriv n f) (v / (2 * π))‖ := by
      rw [ha, hn]
      ring
    _ ≤ (2 * π)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv n f x‖ :=
      mul_le_mul_of_nonneg_left (norm_ft _ _) (by positivity)
end FoldKer792806
end
section
open MeasureTheory Complex Real Set
open scoped Topology
namespace FoldKer800806
noncomputable def E (x : ℝ) : ℝ := dslope Real.exp 0 x
set_option maxHeartbeats 2400000 in
theorem E_mul (x : ℝ) : x * E x = Real.exp x - 1 := by
  simpa [E, smul_eq_mul] using sub_smul_dslope Real.exp 0 x
set_option maxHeartbeats 2400000 in
theorem E_smooth : ContDiff ℝ (⊤ : ℕ∞) E := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p, hp⟩ := analyticAt_rexp (x := 0)
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hh : (fun t : ℝ => (Real.exp t - 1) / t) =ᶠ[𝓝 x] E := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      simp [E, dslope_of_ne Real.exp ht, slope_def_field, div_eq_mul_inv]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.exp t - 1) / t) x from by
      fun_prop (disch := exact hx)).congr_of_eventuallyEq hh.symm
noncomputable def U (z q e : ℝ) : ℝ := q * Real.exp z * E (e*q)
set_option maxHeartbeats 2400000 in
theorem U_at_inv {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    U z q X⁻¹ = X * Real.exp z * (Real.exp (q/X)-1) := by
  have h := E_mul (X⁻¹*q)
  rw [div_eq_inv_mul] at ⊢
  unfold U
  calc
    q * Real.exp z * E (X⁻¹*q) = X * Real.exp z * ((X⁻¹*q)*E (X⁻¹*q)) := by
      field_simp
    _ = _ := by rw [h]
abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ
noncomputable def amplitude (φ ψ : ℝ → ℝ) (z q e : ℝ) : ℝ :=
  φ (Real.exp z) * φ (Real.exp (z+e*q)) * ψ (U z q e)
noncomputable def normalizedZ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*t) p.2.1 p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * U p.1 p.2.1 p.2.2.1 * t *
      E (p.2.2.2.2*t) : ℝ))
noncomputable def normalizedQ (φ ψ : ℝ → ℝ) (p : Params) (t : ℝ) : ℂ :=
  (amplitude φ ψ p.1 (p.2.1+p.2.2.2.2*t) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I* (p.2.2.2.1 * Real.exp (p.1+p.2.2.1*p.2.1) * t *
      E (p.2.2.1*p.2.2.2.2*t) : ℝ))
set_option maxHeartbeats 2400000 in
theorem amplitude_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => amplitude φ ψ p.1 p.2.1 p.2.2) := by
  unfold amplitude U
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => E (p.2.2*p.2.1)) :=
    E_smooth.comp (by fun_prop)
  fun_prop
set_option maxHeartbeats 2400000 in
theorem normalizedZ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedZ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1+p.1.2.2.2.2*p.2,p.1.2.1,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => U p.1.1 p.1.2.1 p.1.2.2.1) := by
    unfold U
    have hE := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.1) from by fun_prop)
    fun_prop
  unfold normalizedZ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * U p.1.1 p.1.2.1 p.1.2.2.1 * p.2)).mul he))).cexp)
set_option maxHeartbeats 2400000 in
theorem normalizedQ_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (normalizedQ φ ψ)) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ =>
      (p.1.1,p.1.2.1+p.1.2.2.2.2*p.2,p.1.2.2.1)) from by fun_prop)
  have he := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => p.1.2.2.1*p.1.2.2.2.2*p.2) from by fun_prop)
  unfold normalizedQ Function.uncurry
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*π*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp ((by fun_prop : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Params × ℝ => p.1.2.2.2.1 * Real.exp (p.1.1+p.1.2.2.1*p.1.2.1) * p.2)).mul he))).cexp)
set_option maxHeartbeats 2400000 in
theorem joint_deriv_smooth (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun p : Params × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : Params × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : Params × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  have ha := hd.clm_apply (contDiff_const (c := (1 : ℝ)))
  simpa only [deriv] using ha
set_option maxHeartbeats 2400000 in
theorem joint_iterated_smooth (n : ℕ) (H : Params → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    have hd := joint_deriv_smooth H hH
    simpa only [iteratedDeriv_succ'] using ih (fun p t => deriv (H p) t) hd
set_option maxHeartbeats 2400000 in
theorem normalized_bounds (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv n (normalizedZ φ ψ p) 0‖ ≤ C ∧
      ‖iteratedDeriv n (normalizedQ φ ψ p) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hz := (joint_iterated_smooth n _ (normalizedZ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  have hq := (joint_iterated_smooth n _ (normalizedQ_smooth φ ψ hφ hψ)).continuous.comp
    (show Continuous (fun p : Params => (p,(0 : ℝ))) from by fun_prop)
  obtain ⟨Cz,hCz⟩ := hS.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨Cq,hCq⟩ := hS.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max 0 (max Cz Cq), le_max_left _ _, ?_⟩
  intro p hpz hpq hpe hpt hpd
  have hp : p ∈ S := ⟨hpz,hpq,hpe,hpt,hpd⟩
  exact ⟨(hCz p hp).trans ((le_max_left Cz Cq).trans (le_max_right _ _)),
    (hCq p hp).trans ((le_max_right Cz Cq).trans (le_max_right _ _))⟩
end FoldKer800806
end
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806
set_option maxHeartbeats 2400000 in
theorem U_z_add (z q e h : ℝ) : U (z+h) q e = Real.exp h * U z q e := by
  simp only [U, Real.exp_add]
  ring
set_option maxHeartbeats 2400000 in
theorem e_mul_U (z q e : ℝ) : e * U z q e = Real.exp z * (Real.exp (e*q)-1) := by
  unfold U
  calc
    e * (q * Real.exp z * E (e*q)) = Real.exp z * ((e*q)*E (e*q)) := by ring
    _ = _ := by rw [E_mul]
set_option maxHeartbeats 2400000 in
theorem U_q_add (z q e h : ℝ) (he : e ≠ 0) :
    U z (q+h) e - U z q e = Real.exp (z+e*q) * h * E (e*h) := by
  apply mul_left_cancel₀ he
  rw [mul_sub, e_mul_U, e_mul_U]
  have hh := E_mul (e*h)
  calc
    Real.exp z * (Real.exp (e*(q+h))-1) - Real.exp z * (Real.exp (e*q)-1) =
      Real.exp z * Real.exp (e*q) * (Real.exp (e*h)-1) := by
        rw [mul_add, Real.exp_add]
        ring
    _ = e * (Real.exp (z+e*q) * h * E (e*h)) := by
      rw [Real.exp_add, ← hh]
      ring
set_option maxHeartbeats 2400000 in
theorem amplitude_at_inv (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    (amplitude φ ψ z q X⁻¹ : ℂ) =
      (φ (Real.exp z) * φ (Real.exp (z+q/X)) : ℝ) *
        (ψ (X * Real.exp z * (Real.exp (q/X)-1)) : ℝ) := by
  simp only [amplitude, U_at_inv hX, div_eq_inv_mul, Complex.ofReal_mul]
set_option maxHeartbeats 2400000 in
theorem normalizedZ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
      lam * U (z+δ*t) q X⁻¹ - lam * U z q X⁻¹ := by
    rw [U_z_add]
    calc
      (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
        lam * U z q X⁻¹ * ((δ*t)*E (δ*t)) := by ring
      _ = _ := by rw [E_mul]; ring
  simp only [normalizedZ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem normalizedQ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * Real.exp (z+X⁻¹*q) * t * E (X⁻¹*δ*t) =
      lam * U z (q+δ*t) X⁻¹ - lam * U z q X⁻¹ := by
    rw [← mul_sub, U_q_add z q X⁻¹ (δ*t) (inv_ne_zero hX)]
    simp only [mul_assoc]
    ring
  simp only [normalizedQ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem norm_phase (u : ℝ) : ‖Complex.exp (-(2*Real.pi*I*(u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp
set_option maxHeartbeats 2400000 in
theorem scaled_iterated_norm (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖iteratedDeriv n (fun t => f (a+δ*t)*c) 0‖ = |δ|^n * ‖iteratedDeriv n f a‖ := by
  rw [iteratedDeriv_mul_const_field, norm_mul, hc, mul_one]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, norm_smul, norm_pow, Real.norm_eq_abs, iteratedDeriv_comp_const_add]
  simp
set_option maxHeartbeats 2400000 in
theorem normalizedZ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun z => kernel φ ψ X lam z q) z‖ := by
  have he : normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedZ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_id.prodMk contDiff_const))
    n δ z _ (norm_phase _)
set_option maxHeartbeats 2400000 in
theorem normalizedQ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun q => kernel φ ψ X lam z q) q‖ := by
  have he : normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedQ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id))
    n δ q _ (norm_phase _)
end FoldKer800806
end
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806
set_option maxHeartbeats 2400000 in
theorem tsupport_iterated_subset (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih
set_option maxHeartbeats 2400000 in
theorem iterated_zero_outside {f : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S)
    (hf : ∀ x, x ∉ S → f x = 0) (n : ℕ) {x : ℝ} (hx : x ∉ S) :
    iteratedDeriv n f x = 0 := by
  by_contra hn
  have hts : tsupport f ⊆ S := closure_minimal
    (fun y hy => by by_contra h; exact hy (hf y h)) hS
  exact hx (hts (tsupport_iterated_subset f n (subset_tsupport _ hn)))
set_option maxHeartbeats 2400000 in
theorem pure_slice_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ,
        ‖iteratedDeriv n (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) z‖ ≤ C*Λ^n ∧
        ‖iteratedDeriv n (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) q‖ ≤ C*Λ^n := by
  obtain ⟨C,hC,hbound⟩ := normalized_bounds (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R n
  refine ⟨C,hC,?_⟩
  intro Λ X lam hΛ hX hlam z q
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact hz ⟨hl,hu⟩
  have hq0 : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact hq (abs_le.mp hb)
  by_cases hz : z ∈ Icc (Real.log (1/2)) (Real.log 32)
  · by_cases hq : q ∈ Icc (-(2*R)) (2*R)
    · have he : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hXp.le, inv_le_one_of_one_le₀ hX⟩
      have hd : Λ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hΛp.le, inv_le_one_of_one_le₀ hΛ⟩
      have ht : lam*Λ⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have hh : |lam*Λ⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΛp)]
          calc
            |lam| * Λ⁻¹ ≤ Λ*Λ⁻¹ := mul_le_mul_of_nonneg_right hlam (inv_nonneg.mpr hΛp.le)
            _ = 1 := mul_inv_cancel₀ hΛp.ne'
        exact abs_le.mp hh
      obtain ⟨hbz,hbq⟩ := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalizedZ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbz
      rw [normalizedQ_derivative_norm _ ψ cutoff_smooth hψ hXp.ne' n] at hbq
      have transfer : ∀ a : ℝ, |Λ⁻¹|^n*a ≤ C → a ≤ C*Λ^n := by
        intro a ha
        rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at ha
        calc
          a = (Λ^n) * ((Λ^n)⁻¹*a) := by field_simp
          _ ≤ (Λ^n)*C := mul_le_mul_of_nonneg_left ha (by positivity)
          _ = _ := by ring
      exact ⟨transfer _ hbz, transfer _ hbq⟩
    · have hzero : (fun z => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
        funext (fun z => hq0 z q hq)
      have hqzero := iterated_zero_outside isClosed_Icc (hq0 z) n hq
      rw [hzero, iteratedDeriv_const_zero, hqzero, norm_zero]
      exact ⟨by positivity, by positivity⟩
  · have hzero : (fun q => kernel (cutoffBump : ℝ → ℝ) ψ X lam z q) = 0 :=
      funext (fun q => hz0 z q hz)
    have hzzero := iterated_zero_outside isClosed_Icc (fun z hz => hz0 z q hz) n hz
    rw [hzero, iteratedDeriv_const_zero, hzzero, norm_zero]
    exact ⟨by positivity, by positivity⟩
end FoldKer800806
end
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806
set_option maxHeartbeats 2400000 in
theorem param_deriv_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℂ) (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => deriv (H p.1) p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (fun p : P × ℝ => fun t : ℝ => H p.1 t)) :=
    hH.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd := hu.fderiv (f := fun p : P × ℝ => fun t : ℝ => H p.1 t)
    (g := fun p : P × ℝ => p.2) contDiff_snd
    (show ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) by simp)
  simpa only [deriv] using hd.clm_apply (contDiff_const (c := (1 : ℝ)))
set_option maxHeartbeats 2400000 in
theorem param_iterated_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (n : ℕ) (H : P → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => iteratedDeriv n (H p.1) p.2) := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih =>
    simpa only [iteratedDeriv_succ'] using
      ih (fun p t => deriv (H p) t) (param_deriv_smooth H hH)
noncomputable def mixedPhase (p : Params) (u v : ℝ) : ℝ :=
  U p.1 p.2.1 p.2.2.1 * u * E (p.2.2.2.2*u) +
    Real.exp (p.1+p.2.2.2.2*u+p.2.2.1*p.2.1) * v * E (p.2.2.1*p.2.2.2.2*v)
noncomputable def normalized (φ ψ : ℝ → ℝ) (p : Params) (u v : ℝ) : ℂ :=
  (amplitude φ ψ (p.1+p.2.2.2.2*u) (p.2.1+p.2.2.2.2*v) p.2.2.1 : ℝ) *
    Complex.exp (2*Real.pi*I*(p.2.2.2.1*mixedPhase p u v : ℝ))
set_option maxHeartbeats 2400000 in
theorem normalized_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => normalized φ ψ p.1.1 p.1.2 p.2) := by
  have ha := (amplitude_smooth φ ψ hφ hψ).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      (p.1.1.1+p.1.1.2.2.2.2*p.1.2,p.1.1.2.1+p.1.1.2.2.2.2*p.2,p.1.1.2.2.1)) from by fun_prop)
  have hE1 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.2.2*p.1.2) from by fun_prop)
  have hE2 := E_smooth.comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.2.2.2*p.2) from by fun_prop)
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => U p.1.1.1 p.1.1.2.1 p.1.1.2.2.1) := by
    unfold U
    have he := E_smooth.comp
      (show ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ => p.1.1.2.2.1*p.1.1.2.1) from by fun_prop)
    fun_prop
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Params × ℝ) × ℝ =>
      p.1.1.2.2.2.1 * mixedPhase p.1.1 p.1.2 p.2) := by
    unfold mixedPhase
    fun_prop
  unfold normalized
  exact (Complex.ofRealCLM.contDiff.comp ha).mul
    (((contDiff_const (c := (2*Real.pi*I : ℂ))).mul
      (Complex.ofRealCLM.contDiff.comp hp)).cexp)
set_option maxHeartbeats 2400000 in
theorem param_mixed_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → ℝ → ℝ → ℂ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ => H p.1.1 p.1.2 p.2))
    (j1 j2 : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : P =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p u) 0) 0) := by
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun p : (P × ℝ) × ℝ =>
      iteratedDeriv j2 (H p.1.1 p.1.2) p.2) :=
    param_iterated_smooth j2 (fun p : P × ℝ => H p.1 p.2) hH
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j2 (H p.1 p.2) 0) := hi.comp hc
  have ho : ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (H p.1 u) 0) p.2) :=
    param_iterated_smooth j1 (fun p u => iteratedDeriv j2 (H p u) 0) he
  have hc' : ContDiff ℝ (⊤ : ℕ∞) (fun p : P => (p,(0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  exact ho.comp hc'
set_option maxHeartbeats 2400000 in
theorem normalized_mixed_smooth (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (j1 j2 : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Params =>
      iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0) :=
  param_mixed_smooth (normalized φ ψ) (normalized_smooth φ ψ hφ hψ) j1 j2
set_option maxHeartbeats 2400000 in
theorem normalized_bound (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (R : ℝ) (j1 j2 : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : Params,
      p.1 ∈ Icc (Real.log (1/2)) (Real.log 32) → p.2.1 ∈ Icc (-(2*R)) (2*R) →
      p.2.2.1 ∈ Icc 0 1 → p.2.2.2.1 ∈ Icc (-1) 1 → p.2.2.2.2 ∈ Icc 0 1 →
      ‖iteratedDeriv j1 (fun u => iteratedDeriv j2 (normalized φ ψ p u) 0) 0‖ ≤ C := by
  let S : Set Params := (Icc (Real.log (1/2)) (Real.log 32)).prod
    ((Icc (-(2*R)) (2*R)).prod ((Icc 0 1).prod ((Icc (-1) 1).prod (Icc 0 1))))
  have hS : IsCompact S := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (normalized_mixed_smooth φ ψ hφ hψ j1 j2).continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro p hz hq he ht hd
  exact (hC p ⟨hz,hq,he,ht,hd⟩).trans (by linarith [le_max_left C 0])
end FoldKerMixed806
end
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806
set_option maxHeartbeats 2400000 in
theorem normalized_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q u v : ℝ) :
    normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u v =
      kernel φ ψ X lam (z+δ*u) (q+δ*v) *
        Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * mixedPhase (z,q,X⁻¹,lam*δ,δ) u v =
      lam * U (z+δ*u) (q+δ*v) X⁻¹ - lam * U z q X⁻¹ := by
    have hq := U_q_add (z+δ*u) q X⁻¹ (δ*v) (inv_ne_zero hX)
    have hz := U_z_add z q X⁻¹ (δ*u)
    have he := E_mul (δ*u)
    dsimp [mixedPhase]
    rw [show X⁻¹*δ*v = X⁻¹*(δ*v) by ring]
    rw [← mul_sub]
    calc
      _ = lam * ((δ*u*E (δ*u))*U z q X⁻¹ +
          Real.exp (z+δ*u+X⁻¹*q)*(δ*v)*E (X⁻¹*(δ*v))) := by ring
      _ = _ := by rw [he, ← hq, hz]; ring
  simp only [normalized, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem scaled_iterated_value (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) :
    iteratedDeriv n (fun t => f (a+δ*t)*c) 0 =
      (δ^n : ℝ) • (iteratedDeriv n f a) * c := by
  rw [iteratedDeriv_mul_const_field]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, iteratedDeriv_comp_const_add]
  simp
set_option maxHeartbeats 2400000 in
theorem mixed_smooth (K : ℝ → ℝ → ℂ)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (n : ℕ) (q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => iteratedDeriv n (K z) q) := by
  exact (param_iterated_smooth n K hK).comp (contDiff_id.prodMk contDiff_const)
set_option maxHeartbeats 2400000 in
theorem normalized_mixed_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (j1 j2 : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv j1 (fun u =>
        iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) 0‖ =
      |δ|^(j1+j2) * ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel φ ψ X lam z') q) z‖ := by
  let c : ℂ := Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ)))
  have he : (fun u => iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) =
      fun u => (δ^j2 : ℝ) •
        iteratedDeriv j2 (kernel φ ψ X lam (z+δ*u)) q * c := by
    funext u
    have hn : normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u =
        fun v => kernel φ ψ X lam (z+δ*u) (q+δ*v)*c := by
      funext v
      exact normalized_eq φ ψ hX lam δ z q u v
    rw [hn]
    exact scaled_iterated_value _
      ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id)) j2 δ q c
  rw [he]
  simp only [Complex.real_smul]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
  have hs := mixed_smooth _ (kernel_smooth φ ψ hφ hψ X lam) j2 q
  have hd := scaled_iterated_value _ hs j1 δ z (1 : ℂ)
  simp only [mul_one] at hd
  rw [hd, norm_mul, norm_mul, norm_phase, mul_one, norm_smul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_add]
  rw [abs_pow]
  ring
end FoldKerMixed806
end
section
open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806
set_option maxHeartbeats 2400000 in
theorem mixed_bounds (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hψ0 : ∀ u : ℝ, R < |u| → ψ u = 0) (j1 j2 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ X lam : ℝ, 1 ≤ Λ → 1 ≤ X → |lam| ≤ Λ →
      ∀ z q : ℝ, ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖ ≤ C*Λ^(j1+j2) := by
  obtain ⟨C,hC,hbound⟩ := normalized_bound (cutoffBump : ℝ → ℝ) ψ cutoff_smooth hψ R j1 j2
  refine ⟨C,hC,?_⟩
  intro Λ X lam hΛ hX hlam z q
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  have hz0 : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hz
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact hz ⟨hl,hu⟩
  have hq0 : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) →
      kernel (cutoffBump : ℝ → ℝ) ψ X lam z q = 0 := by
    intro z q hq
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact hq (abs_le.mp hb)
  by_cases hz : z ∈ Icc (Real.log (1/2)) (Real.log 32)
  · by_cases hq : q ∈ Icc (-(2*R)) (2*R)
    · have he : X⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hXp.le, inv_le_one_of_one_le₀ hX⟩
      have hd : Λ⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hΛp.le, inv_le_one_of_one_le₀ hΛ⟩
      have ht : lam*Λ⁻¹ ∈ Icc (-1 : ℝ) 1 := by
        have hh : |lam*Λ⁻¹| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΛp)]
          calc
            |lam| * Λ⁻¹ ≤ Λ*Λ⁻¹ := mul_le_mul_of_nonneg_right hlam (inv_nonneg.mpr hΛp.le)
            _ = 1 := mul_inv_cancel₀ hΛp.ne'
        exact abs_le.mp hh
      have hb := hbound (z,q,X⁻¹,lam*Λ⁻¹,Λ⁻¹) hz hq he ht hd
      rw [normalized_mixed_norm _ ψ cutoff_smooth hψ hXp.ne' j1 j2] at hb
      rw [abs_of_pos (inv_pos.mpr hΛp), inv_pow] at hb
      calc
        _ = (Λ^(j1+j2)) * ((Λ^(j1+j2))⁻¹ * ‖iteratedDeriv j1 (fun z' =>
          iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) z‖) := by field_simp
        _ ≤ (Λ^(j1+j2))*C := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · have hzero : (fun z' => iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q) = 0 := by
        funext z'
        exact iterated_zero_outside isClosed_Icc (hq0 z') j2 hq
      rw [hzero, iteratedDeriv_const_zero, norm_zero]
      positivity
  · have hinner : ∀ z', z' ∉ Icc (Real.log (1/2)) (Real.log 32) →
        iteratedDeriv j2 (kernel (cutoffBump : ℝ → ℝ) ψ X lam z') q = 0 := by
      intro z' hz'
      have he : kernel (cutoffBump : ℝ → ℝ) ψ X lam z' = 0 := funext (fun q' => hz0 z' q' hz')
      rw [he, iteratedDeriv_const_zero]
    rw [iterated_zero_outside isClosed_Icc hinner j1 hz, norm_zero]
    positivity
set_option maxHeartbeats 2400000 in
theorem kDeriv : ArcsFold.ArcsMJ.KDeriv := by
  intro ψ hψ hc
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hc
  have hb := fun j1 j2 => mixed_bounds ψ hψ hψ0 j1 j2
  choose D hD hbD using hb
  let Rbig : ℝ := max (max |Real.log (1/2)| |Real.log 32|) (2*R) + 1
  refine ⟨(cutoffBump : ℝ → ℝ),1,Rbig,D,cutoff_smooth,cutoff_compact,cutoff_zero,cutoff_one,
    le_rfl,?_,hD,?_⟩
  · dsimp [Rbig]
    have : 0 ≤ max (max |Real.log (1/2)| |Real.log 32|) (2*R) :=
      (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  · intro Λ X lam hΛ hX hlam
    change ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (kernel (cutoffBump : ℝ → ℝ) ψ X lam)) ∧ _
    refine ⟨kernel_smooth _ ψ cutoff_smooth hψ X lam,
      kernel_hasCompactSupport _ ψ cutoff_zero (by linarith) hψ0,?_,
      (fun j1 j2 z q => hbD j1 j2 Λ X lam hΛ hX hlam z q)⟩
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro p hp
    obtain ⟨hl,hu,hq⟩ := kernel_support_bound _ ψ cutoff_zero (by linarith : 0 < X) hψ0 hp
    have hzlo := (neg_abs_le (Real.log (1/2)))
    have hzhi := le_abs_self (Real.log 32)
    have hr1 : |Real.log (1/2)| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_left |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr2 : |Real.log 32| ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right |Real.log (1/2)| |Real.log 32|,
        le_max_left (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    have hr3 : 2*R ≤ Rbig := by
      dsimp [Rbig]
      linarith [le_max_right (max |Real.log (1/2)| |Real.log 32|) (2*R)]
    exact ⟨⟨by linarith,by linarith⟩,abs_le.mp (hq.trans hr3)⟩
end FoldKerMixed806
end
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806
set_option maxHeartbeats 2400000 in
theorem integral_norm_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x : ℝ, ‖f x‖) ≤ B*(b-a) := by
  have he : (∫ x in Icc a b, ‖f x‖) = ∫ x : ℝ, ‖f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, norm_zero])
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (f := fun x => ‖f x‖)
    (s := Icc a b) isCompact_Icc.measure_lt_top
    (fun x hx => by simpa only [Real.norm_eq_abs, abs_norm] using hb x)
  rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _)),
    Real.volume_real_Icc_of_le hab] at hi
  exact hi
set_option maxHeartbeats 2400000 in
theorem norm_angular_le_box (f : ℝ → ℂ) {a b B : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Icc a b → f x = 0) (hb : ∀ x, ‖f x‖ ≤ B) (v : ℝ) :
    ‖angular f v‖ ≤ (2*π)⁻¹*B*(b-a) := by
  rw [angular_eq, norm_mul, norm_inv]
  have hn : ‖(2*π : ℂ)‖ = 2*π := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ 2*π by positivity)
  rw [hn]
  have hi : ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤ B*(b-a) := by
    have he : (∫ x in Icc a b, f x * Complex.exp (-((v : ℂ)*x*I))) =
        ∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, zero_mul])
    rw [← he]
    have hh := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Icc a b)
      (f := fun x => f x * Complex.exp (-((v : ℂ)*x*I)))
      isCompact_Icc.measure_lt_top (fun x hx => by
        simpa [norm_mul, Complex.norm_exp] using hb x)
    rwa [Real.volume_real_Icc_of_le hab] at hh
  calc
    (2*π)⁻¹ * ‖∫ x : ℝ, f x * Complex.exp (-((v : ℂ)*x*I))‖ ≤
      (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring
set_option maxHeartbeats 2400000 in
theorem angular_const_mul (f : ℝ → ℂ) (c : ℂ) (v : ℝ) :
    angular (fun x => c*f x) v = c*angular f v := by
  simp only [angular_eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring
set_option maxHeartbeats 2400000 in
theorem doubleAngular_inner_moment (K : ℝ → ℝ → ℂ) {a b c d B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K))
    (hz : ∀ z q : ℝ, z ∉ Icc a b → K z q = 0)
    (hq : ∀ z q : ℝ, q ∉ Icc c d → K z q = 0)
    (n : ℕ) (hbound : ∀ z q : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ ≤ B)
    (v s : ℝ) :
    |s|^n * ‖doubleAngular K v s‖ ≤ (2*π)⁻¹*((2*π)⁻¹*B*(b-a))*(d-c) := by
  let A : ℝ → ℂ := fun q => angular (fun z => K z q) s
  have hA : ∀ q : ℝ, ‖(s : ℂ)^n*A q‖ ≤ (2*π)⁻¹*B*(b-a) := by
    intro q
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hs : ContDiff ℝ n (fun z => K z q) :=
      (hKs.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))
    have hc : HasCompactSupport (fun z => K z q) :=
      HasCompactSupport.intro isCompact_Icc (fun z h => hz z q h)
    calc
      |s|^n * ‖A q‖ ≤ (2*π)⁻¹*∫ z : ℝ, ‖iteratedDeriv n (fun z => K z q) z‖ :=
        angular_moment_le n hs hc s
      _ ≤ (2*π)⁻¹*(B*(b-a)) := mul_le_mul_of_nonneg_left
        (integral_norm_le_box _ hab
          (fun z h => iterated_zero_outside isClosed_Icc (fun z h => hz z q h) n h)
          (fun z => hbound z q)) (by positivity)
      _ = _ := by ring
  have hA0 : ∀ q, q ∉ Icc c d → (s : ℂ)^n*A q = 0 := by
    intro q h
    dsimp [A]
    rw [partial_angular_zero K hq h, mul_zero]
  have hh := norm_angular_le_box (fun q => (s : ℂ)^n*A q) hcd hA0 hA v
  rw [angular_const_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh
end FoldKer800806
end
section
open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806
set_option maxHeartbeats 2400000 in
theorem uniformMoments : FoldKer792806.UniformMoments := by
  intro ψ hψ hcψ
  obtain ⟨R,hR,hψ0⟩ := compact_support_radius hcψ
  choose C hC hbounds using (fun n : ℕ => pure_slice_bounds ψ hψ hψ0 n)
  let W : ℝ := (2*π)⁻¹*(2*π)⁻¹*(Real.log 32-Real.log (1/2))*(4*R)
  refine ⟨fun n => max (W*C 0) (W*C n), ?_⟩
  intro Λ X lam hΛ hX hlam
  have hΛp : 0 < Λ := by linarith
  have hXp : 0 < X := by linarith
  let K := kernel (cutoffBump : ℝ → ℝ) ψ X lam
  have hKs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K) :=
    kernel_smooth _ ψ cutoff_smooth hψ X lam
  have hKc : HasCompactSupport (Function.uncurry K) :=
    kernel_hasCompactSupport _ ψ cutoff_zero hXp hψ0
  have hab : Real.log (1/2) ≤ Real.log 32 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hcd : -(2*R) ≤ 2*R := by linarith
  have hz : ∀ z q : ℝ, z ∉ Icc (Real.log (1/2)) (Real.log 32) → K z q = 0 := by
    intro z q h
    by_contra hn
    obtain ⟨hl,hu,_⟩ := kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn
    exact h ⟨hl,hu⟩
  have hq : ∀ z q : ℝ, q ∉ Icc (-(2*R)) (2*R) → K z q = 0 := by
    intro z q h
    by_contra hn
    have hb := (kernel_support_bound _ ψ cutoff_zero hXp hψ0 hn).2.2
    exact h (abs_le.mp hb)
  have hs_moment : ∀ (n : ℕ) (v s : ℝ),
      |s|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    have hh := doubleAngular_inner_moment K hab hcd hKs hz hq n
      (fun z q => (hbounds n Λ X lam hΛ hX hlam z q).1) v s
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(Real.log 32-Real.log (1/2)))*
          (2*R-(-(2*R))) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  have hv_moment : ∀ (n : ℕ) (v s : ℝ),
      |v|^n * ‖doubleAngular K v s‖ ≤ W*C n*Λ^n := by
    intro n v s
    rw [doubleAngular_swap K hKs.continuous hKc v s]
    have hswap : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun q z => K z q)) := by
      change ContDiff ℝ (⊤ : ℕ∞) ((Function.uncurry K) ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      exact hKs.comp (contDiff_snd.prodMk contDiff_fst)
    have hh := doubleAngular_inner_moment (fun q z => K z q) hcd hab hswap
      (fun q z h => hq z q h) (fun q z h => hz z q h) n
      (fun q z => (hbounds n Λ X lam hΛ hX hlam z q).2) s v
    calc
      _ ≤ (2*π)⁻¹*((2*π)⁻¹*(C n*Λ^n)*(2*R-(-(2*R))))*
          (Real.log 32-Real.log (1/2)) := hh
      _ = W*C n*Λ^n := by dsimp [W]; ring
  dsimp only
  intro n v s
  have h0 : ‖doubleAngular K v s‖ ≤ W*C 0 := by
    simpa only [pow_zero, one_mul, mul_one] using hs_moment 0 v s
  have normalized : ∀ a : ℝ, |a|^n*‖doubleAngular K v s‖ ≤ W*C n*Λ^n →
      (|a|/Λ)^n*‖doubleAngular K v s‖ ≤ max (W*C 0) (W*C n) := by
    intro a ha
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hΛp n)]
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hΛp.le n))
  exact ⟨h0.trans (le_max_left _ _), normalized v (hv_moment n v s),
    normalized s (hs_moment n v s)⟩
set_option maxHeartbeats 2400000 in
theorem kerInv : ArcsFold.ArcsMJ.KerInv := FoldKer792806.kerInv_of_uniformMoments uniformMoments
end FoldKer800806
end
section
namespace FoldKerGate806
set_option maxHeartbeats 2400000 in
theorem assembly : ArcsFold.ArcsMJ.KerInvAssembly := by
  intro _
  exact FoldKer800806.kerInv
end FoldKerGate806
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem aval_pos (X : Data) (b : Tup X) : 0 < aval b := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h := (b i).2
  simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
  exact h.2.pos
set_option maxHeartbeats 2400000 in
theorem amgm (lam x y : ℝ) (hl : 0 < lam) : x * y ≤ (lam * x ^ 2 + lam⁻¹ * y ^ 2) / 2 := by
  have key : lam * x ^ 2 + lam⁻¹ * y ^ 2 - 2 * (x * y) = lam⁻¹ * (lam * x - y) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ lam⁻¹ * (lam * x - y) ^ 2 := by positivity
  linarith
set_option maxHeartbeats 2400000 in
theorem shift_bound (g : ℝ → ℂ) (hg : Continuous g) (s T T' : ℝ) (hT : 0 ≤ T)
    (hs : |s| + T ≤ T') :
    (∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) ≤ ∫ t in (-T')..T', ‖g t‖ ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
  have h1 := neg_abs_le s
  have h2 := le_abs_self s
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖g u‖ ^ 2)).intervalIntegrable _ _
set_option maxHeartbeats 2400000 in
theorem mono_bound (f : ℝ → ℂ) (hf : Continuous f) (T T' : ℝ) (hT : 0 ≤ T) (hTT : T ≤ T') :
    (∫ t in (-T)..T, ‖f t‖ ^ 2) ≤ ∫ t in (-T')..T', ‖f t‖ ^ 2 := by
  apply intervalIntegral.integral_mono_interval
  · linarith
  · linarith
  · linarith
  · exact Filter.Eventually.of_forall (fun u => by positivity)
  · exact (by fun_prop : Continuous (fun u => ‖f u‖ ^ 2)).intervalIntegrable _ _
set_option maxHeartbeats 2400000 in
theorem integral_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t : ℝ, if |t| ≤ T then φ t else 0) = ∫ t in (-T)..T, φ t := by
  have hset : {t : ℝ | |t| ≤ T} = Set.Icc (-T) T := by
    ext t; simp [abs_le]
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]
set_option maxHeartbeats 2400000 in
theorem integrable_ite_abs (φ : ℝ → ℝ) (hφ : Continuous φ) (T : ℝ) :
    Integrable (fun t : ℝ => if |t| ≤ T then φ t else 0) := by
  have heq : (fun t : ℝ => if |t| ≤ T then φ t else 0) = Set.indicator (Set.Icc (-T) T) φ := by
    funext t
    simp only [Set.indicator, Set.mem_Icc, abs_le]
  rw [heq]
  exact (hφ.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
set_option maxHeartbeats 2400000 in
theorem cont_cpow_nat (n : ℕ) (hn : 0 < n) :
    Continuous (fun t : ℝ => ((n : ℕ) : ℂ) ^ ((t : ℂ) * I)) :=
  (continuous_ofReal.mul continuous_const).const_cpow (Or.inl (by exact_mod_cast hn.ne'))
set_option maxHeartbeats 2400000 in
theorem cont_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (ArcsFold.ArcsMV.dpoly N a) := by
  unfold ArcsFold.ArcsMV.dpoly
  apply continuous_finset_sum
  intro n hn
  have h1 := (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (cont_cpow_nat n (by omega))
set_option maxHeartbeats 2400000 in
theorem cont_Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) :
    Continuous (Bl X Y η μ ρ) := by
  unfold Bl
  apply continuous_const.mul
  apply continuous_finset_sum
  intro b _
  exact continuous_const.mul (cont_cpow_nat _ (aval_pos X b))
set_option maxHeartbeats 2400000 in
theorem cont_Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) :
    Continuous (Qp X Y η μ ρ M N q s0 χm χk α β) := by
  have h1 := cont_Bl X Y η μ ρ
  have h2 : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have h3 : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  exact (h1.mul h2).mul h3
set_option maxHeartbeats 2400000 in
theorem norm_phase (Z : ℝ) (hZ : 0 < Z) (s : ℝ) : ‖((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  simp
set_option maxHeartbeats 2400000 in
theorem cont_phase (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun s : ℝ => ((Z : ℝ) : ℂ) ^ (-((s : ℂ) * I))) :=
  (continuous_ofReal.mul continuous_const).neg.const_cpow (Or.inl (by exact_mod_cast hZ.ne'))
set_option maxHeartbeats 2400000 in
theorem F_le (F : ℝ → ℝ → ℂ) (CF D : ℝ) (j : ℕ) (hD : 0 < D)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ))) :
    0 ≤ CF ∧ ∀ v s, ‖F v s‖ ≤ CF := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  refine ⟨hCF, fun v s => ?_⟩
  have hv1 : 1 ≤ 1 + |v| / D := by
    have := div_nonneg (abs_nonneg v) hD.le
    linarith
  have hs1 : 1 ≤ 1 + |s| / D := by
    have := div_nonneg (abs_nonneg s) hD.le
    linarith
  have hj : -(j : ℝ) ≤ 0 := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have h1 : (1 + |v| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 hj
  have h2 : (1 + |s| / D) ^ (-(j : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 hj
  have h2' : 0 ≤ (1 + |s| / D) ^ (-(j : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖F v s‖ ≤ CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)) := hFb v s
    _ ≤ CF * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCF) h2 h2' (by linarith)
    _ = CF := by ring
end ArcIntFold811
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem main_core (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (Hs : ℝ)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF R T T' a b : ℝ) (hCF : 0 ≤ CF) (hR : 0 ≤ R) (hT : 0 ≤ T) (hTT : T ≤ T')
    (hRT : R + T ≤ T') (hFb : ∀ v s, ‖F v s‖ ≤ CF)
    (ha : (∫ t in (-T')..T', ‖f t‖ ^ 2) ≤ a) (hb : (∫ t in (-T')..T', ‖g t‖ ^ 2) ≤ b)
    (ha0 : 0 < a) (hb0 : 0 < b) :
    Integrable (fun p : ℝ × ℝ =>
      if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0‖ ≤
      2 * R * CF * Real.sqrt (a * b) := by
  set Φ : ℝ × ℝ → ℂ := fun p => F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 with hΦdef
  have hΦ : Continuous Φ := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / Hs) p.1) :=
      hF.comp ((continuous_snd.div_const Hs).prodMk continuous_fst)
    exact ((h1.mul (hf.comp continuous_snd)).mul
      (hg.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  constructor
  · have hGeq : (fun p : ℝ × ℝ =>
        if |p.1| ≤ R ∧ |p.2| ≤ T then F (p.2 / Hs) p.1 * f p.2 * g (p.1 - p.2) * ph p.1 else 0) =
        Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-T) T) Φ := by
      funext p
      simp only [Set.indicator, Set.mem_prod, Set.mem_Icc, abs_le, hΦdef]
    rw [hGeq]
    exact (hΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · set lam : ℝ := Real.sqrt b / Real.sqrt a with hlam
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
    have hl : 0 < lam := div_pos hsb hsa
    have inner : ∀ s : ℝ, ‖∫ t : ℝ,
        (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
        if |s| ≤ R then CF * Real.sqrt (a * b) else 0 := by
      intro s
      by_cases hsR : |s| ≤ R
      · rw [if_pos hsR]
        have hpt : ∀ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ ≤
            (if |t| ≤ T then CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
          intro t
          by_cases htT : |t| ≤ T
          · rw [if_pos ⟨hsR, htT⟩, if_pos htT, norm_mul, norm_mul, norm_mul, hph1, mul_one]
            have h1 := hFb (t / Hs) s
            have h2 := amgm lam ‖f t‖ ‖g (s - t)‖ hl
            have h3 : 0 ≤ ‖f t‖ * ‖g (s - t)‖ := by positivity
            calc ‖F (t / Hs) s‖ * ‖f t‖ * ‖g (s - t)‖ = ‖F (t / Hs) s‖ * (‖f t‖ * ‖g (s - t)‖) := by
                  ring
              _ ≤ CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
                  mul_le_mul h1 h2 h3 hCF
          · have hn : ¬ (|s| ≤ R ∧ |t| ≤ T) := fun h => htT h.2
            rw [if_neg hn, if_neg htT, norm_zero]
        have hcont : Continuous (fun t : ℝ =>
            CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)) := by fun_prop
        calc ‖∫ t : ℝ, (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
            ≤ ∫ t : ℝ, ‖(if |s| ≤ R ∧ |t| ≤ T then
                F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (if |t| ≤ T then
                CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) else 0) := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun t => norm_nonneg _)
              · exact integrable_ite_abs _ hcont T
              · exact Filter.Eventually.of_forall hpt
          _ = ∫ t in (-T)..T, CF * ((lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2) :=
              integral_ite_abs _ hcont T hT
          _ = CF / 2 * (lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) +
                lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2) := by
              have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
              have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume (-T) T :=
                (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
                ← intervalIntegral.integral_const_mul]
              congr 1
              funext t
              ring
          _ ≤ CF / 2 * (lam * a + lam⁻¹ * b) := by
              have e1 := le_trans (mono_bound f hf T T' hT hTT) ha
              have e2 := le_trans (shift_bound g hg s T T' hT (by linarith)) hb
              have : lam * (∫ t in (-T)..T, ‖f t‖ ^ 2) + lam⁻¹ * ∫ t in (-T)..T, ‖g (s - t)‖ ^ 2 ≤
                  lam * a + lam⁻¹ * b := by
                have hli : 0 < lam⁻¹ := inv_pos.2 hl
                nlinarith
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = CF * Real.sqrt (a * b) := by
              rw [hlam, Real.sqrt_mul ha0.le]
              have ea : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha0.le).symm
              have eb : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb0.le).symm
              field_simp
              nth_rewrite 1 [ea]
              nth_rewrite 2 [eb]
              ring
      · rw [if_neg hsR]
        have hz : (fun t : ℝ => (if |s| ≤ R ∧ |t| ≤ T then
            F (t / Hs) s * f t * g (s - t) * ph s else 0)) = fun _ => 0 := by
          funext t
          rw [if_neg (fun h => hsR h.1)]
        rw [hz, integral_zero, norm_zero]
    have hc0 : 0 ≤ CF * Real.sqrt (a * b) := by positivity
    calc ‖∫ s : ℝ, ∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖
        ≤ ∫ s : ℝ, ‖∫ t : ℝ,
          (if |s| ≤ R ∧ |t| ≤ T then F (t / Hs) s * f t * g (s - t) * ph s else 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, (if |s| ≤ R then CF * Real.sqrt (a * b) else 0) := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun s => norm_nonneg _)
          · exact integrable_ite_abs _ continuous_const R
          · exact Filter.Eventually.of_forall inner
      _ = ∫ s in (-R)..R, CF * Real.sqrt (a * b) := integral_ite_abs _ continuous_const R hR
      _ = 2 * R * CF * Real.sqrt (a * b) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          ring
end ArcIntFold811
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem arcIntMain : ArcsFold.ArcsMJ.ArcIntMain := by
  intro hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX
    hv0 j
  have hAd : 0 < (A + Bd + 1) / 2 := by linarith
  obtain ⟨Cf0, hCf⟩ := hL2B K0 hK0 c κ θ Bq (Bd + 2) Bd C ((A + Bd + 1) / 2) cY cX v0 η0 hη0 hsupp
    hc hκ0 hκ1 hθ0 hθ1 hBq (by linarith) hBd hC hAd hcY hcX hv0
  refine ⟨Cf0, fun Cflat hCflat => ?_⟩
  obtain ⟨Kb, xb, hKb⟩ := hCf Cflat hCflat
  refine ⟨2 * max Kb 1, max xb (Real.exp 2), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  have hxe : Real.exp 2 ≤ x := le_of_max_le_right hx
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hx1 : 1 ≤ x := le_trans he2 hxe
  have hL : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hb1 := hKb x (le_of_max_le_left hx) X hX k M N μ1 q s1 χm1 χk1 ρ1 α1 β1 hB hw hv hq1 hq2
    hs1 hs1' hMx hNx hMN hμ1 hρ1 hα1 hβ1 hβ1'
  have hb2 := hKb x (le_of_max_le_left hx) X hX k M N μ2 q s2 χm2 χk2 ρ2 α2 β2 hB hw hv hq1 hq2
    hs2 hs2' hMx hNx hMN hμ2 hρ2 hα2 hβ2 hβ2'
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
      (t : ℝ), ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 =
      ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 := by
    intro μ ρ s0 χm χk α β t
    simp only [Qp, norm_mul, mul_pow]
  simp only [hsq] at hb1 hb2
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hKm : 0 < max Kb 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : 0 < L ^ Bd := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hCF, hFle⟩ := F_le F CF (L ^ Bd) j hDpos hFb
  set E : ℝ := L ^ (-(2 * ((A + Bd + 1) / 2))) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos hL0 _
  set a : ℝ := max Kb 1 * E / (s1 : ℝ) with hadef
  set b : ℝ := max Kb 1 * E / (s2 : ℝ) with hbdef
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ ^ 2) ≤ a := by
    refine le_trans hb1 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs1R.le
  have hb : (∫ t in (-(M * N * L ^ (Bd + 2)))..(M * N * L ^ (Bd + 2)),
      ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 t‖ ^ 2) ≤ b := by
    refine le_trans hb2 ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le) hs2R.le
  have hR0 : 0 ≤ L ^ (Bd + 1) := Real.rpow_nonneg hL0.le _
  have hpow : L ^ (Bd + 2) = L ^ (Bd + 1) * L := by
    rw [show Bd + 2 = (Bd + 1) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  have hT0 : 0 ≤ M * N * L ^ (Bd + 1) := by positivity
  have hTT : M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have h1 : L ^ (Bd + 1) ≤ L ^ (Bd + 1) * L := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRT : L ^ (Bd + 1) + M * N * L ^ (Bd + 1) ≤ M * N * L ^ (Bd + 2) := by
    rw [hpow]
    have e : M * N * (L ^ (Bd + 1) * L) - (L ^ (Bd + 1) + M * N * L ^ (Bd + 1)) =
        L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) := by ring
    have h1 : 0 ≤ (M * N - 1) * (L - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ L ^ (Bd + 1) * ((M * N - 1) * (L - 1) + (L - 2)) :=
      mul_nonneg hR0 (by linarith)
    linarith
  have core := main_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) F hF (M * N)
    (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (cont_phase _ hZ) (norm_phase _ hZ) CF (L ^ (Bd + 1)) (M * N * L ^ (Bd + 1))
    (M * N * L ^ (Bd + 2)) a b hCF hR0 hT0 hTT hRT hFle ha hb ha0 hb0
  have hE : L ^ (Bd + 1) * E = L ^ (-A) := by
    rw [hEdef, ← Real.rpow_add hL0]
    congr 1
    ring
  have hsab : Real.sqrt (a * b) = max Kb 1 * E / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
    have : a * b = (max Kb 1 * E) ^ 2 / ((s1 : ℝ) * (s2 : ℝ)) := by
      rw [hadef, hbdef]
      field_simp
    rw [this, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  intro H Rcut
  refine ⟨core.1, le_trans core.2 (le_of_eq ?_)⟩
  rw [hsab, ← hE]
  ring
end ArcIntFold811
end
section
open Complex Real Finset MeasureTheory
namespace FoldProof810
set_option maxHeartbeats 2400000 in
lemma band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩
set_option maxHeartbeats 2400000 in
lemma dyadic_pos (w : ℝ) (n : ℕ) : 0 < (2 : ℝ) ^ n * Real.exp w := by positivity
set_option maxHeartbeats 2400000 in
lemma log_dyadic (w : ℝ) (n : ℕ) :
    Real.log ((2 : ℝ) ^ n * Real.exp w) = (n : ℝ) * Real.log 2 + w := by
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
set_option maxHeartbeats 2400000 in
lemma dyadic_partition {w c : ℝ} (hw : 1 ≤ w) (hc : 2 ≤ c)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) :
    let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp w
    let ps : ℕ → Finset ℕ := fun n => A.filter (fun (p : ℕ) => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
    ∃ J : Finset ℕ,
      (J.card : ℝ) ≤ 2 * c * w ∧ A = J.biUnion ps ∧
      (∀ n ∈ J, ∀ m ∈ J, n ≠ m → Disjoint (ps n) (ps m)) ∧
      ∀ n ∈ J, Real.log (pv n) ≤ c * w := by
  classical
  dsimp only
  let d := (c - 1) * w / Real.log 2
  let J := Finset.range (⌊d⌋₊ + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  have hcw : 0 ≤ (c - 1) * w := mul_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ d := div_nonneg hcw hl2.le
  have hdle : d ≤ 2 * (c - 1) * w := by
    apply (div_le_iff₀ hl2).mpr
    nlinarith [mul_nonneg hcw (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have hJ : ∀ n ∈ J, (n : ℝ) ≤ d := by
    intro n hn
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).trans (Nat.floor_le hd)
  have hlog : ∀ n ∈ J, Real.log ((2 : ℝ) ^ n * Real.exp w) ≤ c * w := by
    intro n hn
    rw [log_dyadic]
    have := (le_div_iff₀ hl2).mp (hJ n hn)
    linarith
  have hdis : ∀ n m : ℕ, n ≠ m →
      Disjoint (A.filter (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp w)))
        (A.filter (fun (p : ℕ) => (2 : ℝ) ^ m * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ m * Real.exp w))) := by
    intro n m hne
    apply Finset.disjoint_left.mpr
    intro p hpn hpm
    have hn := (Finset.mem_filter.mp hpn).2
    have hm := (Finset.mem_filter.mp hpm).2
    have key : ∀ a b : ℕ, a < b → 2 * ((2 : ℝ) ^ a * Real.exp w) ≤ (2 : ℝ) ^ b * Real.exp w := by
      intro a b hab
      have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.succ_le_of_lt hab)
      have := mul_le_mul_of_nonneg_right hh (Real.exp_pos w).le
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
    rcases lt_or_gt_of_ne hne with hnm | hmn
    · exact (not_lt_of_ge (key n m hnm |>.trans hm.1)) hn.2
    · exact (not_lt_of_ge (key m n hmn |>.trans hn.1)) hm.2
  refine ⟨J, ?_, ?_, fun n _ m _ hne => hdis n m hne, hlog⟩
  · simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have := Nat.floor_le hd
    nlinarith
  · apply Finset.ext
    intro p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      have hp0 : 0 < (p : ℝ) := (Real.exp_pos w).trans (hA p hp).1
      have hpl : w < Real.log (p : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos w) (hA p hp).1
      have hpu : Real.log (p : ℝ) ≤ c * w := by
        simpa only [Real.log_exp] using Real.log_le_log hp0 (hA p hp).2
      let r := (Real.log (p : ℝ) - w) / Real.log 2
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hrd : r ≤ d := (div_le_div_iff_of_pos_right hl2).mpr (by nlinarith)
      refine ⟨⌊r⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hrd)), hp, ?_, ?_⟩
      · apply (Real.log_le_log_iff (dyadic_pos w _) hp0).mp
        rw [log_dyadic]
        have := (le_div_iff₀ hl2).mp (Nat.floor_le hr)
        linarith
      · apply (Real.log_lt_log_iff hp0 (by positivity)).mp
        rw [Real.log_mul (by norm_num) (ne_of_gt (dyadic_pos w _)), log_dyadic]
        have := (div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one r)
        nlinarith
    · rintro ⟨n, _, hp, _⟩
      exact hp
set_option maxHeartbeats 2400000 in
lemma cut_weight_norm {ρ : ℕ → ℂ} (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    {P : ℝ} (hP : 0 < P) (p : ℕ) :
    ‖(if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0)‖ ≤ 1 := by
  split_ifs with hp
  · have hp0 : 0 < (p : ℝ) := hP.trans_le hp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP,
      Complex.norm_natCast]
    exact (div_le_one hp0).mpr ((mul_le_mul_of_nonneg_right (hρ p) hP.le).trans (by simpa using hp))
  · simp
set_option maxHeartbeats 2400000 in
lemma piece_polynomial {A : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (ρ : ℕ → ℂ) (hA : ∀ p ∈ A, P ≤ (p : ℝ)) (τ : ℝ) :
    ArcsFold.ArcsMV.Ps P A (fun (p : ℕ) => if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0) τ =
      ∑ p ∈ A, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
  classical
  rw [ArcsFold.ArcsMV.Ps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [if_pos (hA p hp)]
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp
set_option maxHeartbeats 2400000 in
theorem pieces : ArcsFold.ArcsMJ.Pieces := by
  classical
  intro K0 hK0 c κ Cflat cY L θ X hX k hc hCf hL hB hθ ρ hρ i
  dsimp only
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlogL : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have hw : 1 ≤ X.w i := by
    have := hB.2.2.1 i
    nlinarith
  obtain ⟨J, hcard, hcover, hdis, hlog⟩ := dyadic_partition hw hc (ArcsFold.Dirty.P X i)
    (fun p hp => (band_mem_bounds hB hp).2)
  refine ⟨J, hcard.trans (by nlinarith [hθ i]), hcover, hdis, ?_, ?_⟩
  · intro n hn
    have hpv := dyadic_pos (X.w i) n
    refine ⟨hpv, ?_, hlog n hn, (hlog n hn).trans (hθ i), ?_, ?_, ?_⟩
    · have hbase : L ^ Cflat ≤ Real.exp (X.w i) := by
        rw [Real.rpow_def_of_pos hL0]
        exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hB.2.2.1 i)
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (X.w i)).le
      nlinarith [Real.exp_pos (X.w i)]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpa, hpn⟩
      exact ⟨(band_mem_bounds hB hpa).1, hpn⟩
    · exact cut_weight_norm hρ hpv
    · intro p hp
      exact if_pos (Finset.mem_filter.mp hp).2.1
  · intro τ
    calc
      _ = ∑ n ∈ J, ∑ p ∈ (ArcsFold.Dirty.P X i).filter
            (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp (X.w i) ≤ (p : ℝ) ∧
              (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp (X.w i))),
            ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
          conv_lhs => rw [hcover]
          exact Finset.sum_biUnion (fun n hn m hm hne => hdis n hn m hm hne)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (piece_polynomial (dyadic_pos (X.w i) n) ρ
            (fun p hp => (Finset.mem_filter.mp hp).2.1) τ).symm
end FoldProof810
end
section
namespace FoldRoot810
set_option maxHeartbeats 2400000 in
theorem arcl2b_of (h1 : ArcsFold.ArcsMJ.GHat) (h2 : ArcsFold.ArcsMJ.BlFactor)
    (h3 : ArcsFold.ArcsMJ.Pieces) (h4 : ArcsFold.ArcsMJ.ArcL2BAssembly) : ArcsFold.ArcsMJ.ArcL2B :=
  h4 h1 h2 h3
end FoldRoot810
end
section
namespace ArcIntTail802
open MeasureTheory
noncomputable def shellS (r : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-r)
set_option maxHeartbeats 2400000 in
theorem summable_shell (r : ℝ) (hr : 1 < r) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-r)) := by
  have h := (Real.summable_nat_rpow_inv (p := r)).2 hr
  have h2 := (summable_nat_add_iff 1).2 h
  refine h2.congr (fun n => ?_)
  push_cast
  rw [Real.rpow_neg (by positivity)]
set_option maxHeartbeats 2400000 in
theorem shellS_nonneg (r : ℝ) : 0 ≤ shellS r :=
  tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)
def shell (a : ℝ) (n : ℕ) : Set ℝ := {t : ℝ | (n : ℝ) * a ≤ |t| ∧ |t| < ((n : ℝ) + 1) * a}
set_option maxHeartbeats 2400000 in
theorem shell_meas (a : ℝ) (n : ℕ) : MeasurableSet (shell a n) := by
  have h1 : MeasurableSet {t : ℝ | (n : ℝ) * a ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h2 : MeasurableSet {t : ℝ | |t| < ((n : ℝ) + 1) * a} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  exact h1.inter h2
set_option maxHeartbeats 2400000 in
theorem shell_disj (a : ℝ) (ha : 0 < a) : Pairwise (Function.onFun Disjoint (shell a)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  obtain ⟨h1, h2⟩ := ht1
  obtain ⟨h3, h4⟩ := ht2
  apply hnm
  have e1 : (n : ℝ) < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h4) ha.le
  have e2 : (m : ℝ) < (n : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h3 h2) ha.le
  have f1 : n < m + 1 := by exact_mod_cast e1
  have f2 : m < n + 1 := by exact_mod_cast e2
  omega
set_option maxHeartbeats 2400000 in
theorem shell_cover (a : ℝ) (ha : 0 < a) : (⋃ n : ℕ, shell a n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⌊|t| / a⌋₊, ?_⟩
  show (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| ∧ |t| < ((⌊|t| / a⌋₊ : ℝ) + 1) * a
  constructor
  · have h := Nat.floor_le (div_nonneg (abs_nonneg t) ha.le)
    calc (⌊|t| / a⌋₊ : ℝ) * a ≤ |t| / a * a := mul_le_mul_of_nonneg_right h ha.le
      _ = |t| := div_mul_cancel₀ _ ha.ne'
  · have h := Nat.lt_floor_add_one (|t| / a)
    calc |t| = |t| / a * a := (div_mul_cancel₀ _ ha.ne').symm
      _ < ((⌊|t| / a⌋₊ : ℝ) + 1) * a := mul_lt_mul_of_pos_right h ha
set_option maxHeartbeats 2400000 in
theorem shell_sub (a : ℝ) (n : ℕ) :
    shell a n ⊆ Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
      Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a) := by
  intro t ht
  obtain ⟨h1, h2⟩ := ht
  have e : ((n : ℝ) + 1) * a = (n : ℝ) * a + a := by ring
  rw [e] at h2
  rcases le_or_gt 0 t with h | h
  · left
    rw [abs_of_nonneg h] at h1 h2
    exact ⟨h1, h2.le⟩
  · right
    rw [abs_of_neg h] at h1 h2
    constructor <;> linarith
set_option maxHeartbeats 2400000 in
theorem w1 (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (a c r : ℝ) (ha : 0 < a)
    (hr : 1 < r) (hI : ∀ u : ℝ, (∫ t in u..(u + a), f t) ≤ c) :
    (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r))) ≤ ENNReal.ofReal (2 * c * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 t)) (hI 0)
  have hS := shellS_nonneg r
  have hIcc : ∀ u : ℝ, (∫⁻ t in Set.Icc u (u + a), ENNReal.ofReal (f t)) ≤ ENNReal.ofReal c := by
    intro u
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc (ae_of_all _ (fun t => hf0 t))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact hI u
  have hshell : ∀ n : ℕ, (∫⁻ t in shell a n, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (2 * c) := by
    intro n
    calc (∫⁻ t in shell a n, ENNReal.ofReal (f t))
        ≤ ∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a) ∪
            Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_mono_set (shell_sub a n)
      _ ≤ (∫⁻ t in Set.Icc ((n : ℝ) * a) ((n : ℝ) * a + a), ENNReal.ofReal (f t)) +
            ∫⁻ t in Set.Icc (-((n : ℝ) * a) - a) (-((n : ℝ) * a) - a + a), ENNReal.ofReal (f t) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add (hIcc _) (hIcc _)
      _ = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc hc]
          ring_nf
  have hw : ∀ n : ℕ, ∀ t ∈ shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) := by
    intro n t ht
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (n : ℝ) + 1 ≤ 1 + |t| / a := by
      have : (n : ℝ) ≤ |t| / a := (le_div_iff₀ ha).2 ht.1
      linarith
    have h2 : (1 + |t| / a) ^ (-r) ≤ ((n : ℝ) + 1) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    calc f t * (1 + |t| / a) ^ (-r) ≤ f t * ((n : ℝ) + 1) ^ (-r) :=
          mul_le_mul_of_nonneg_left h2 (hf0 t)
      _ = ((n : ℝ) + 1) ^ (-r) * f t := mul_comm _ _
  calc (∫⁻ t, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
      = ∫⁻ t in ⋃ n : ℕ, shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) := by
        rw [shell_cover a ha, Measure.restrict_univ]
    _ = ∑' n : ℕ, ∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)) :=
        lintegral_iUnion (shell_meas a) (shell_disj a ha) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
        apply ENNReal.tsum_le_tsum
        intro n
        calc (∫⁻ t in shell a n, ENNReal.ofReal (f t * (1 + |t| / a) ^ (-r)))
            ≤ ∫⁻ t in shell a n, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (f t) :=
              setLIntegral_mono' (shell_meas a n) (hw n)
          _ = ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ∫⁻ t in shell a n, ENNReal.ofReal (f t) :=
              lintegral_const_mul _ hf.measurable.ennreal_ofReal
          _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) * ENNReal.ofReal (2 * c) := by
              gcongr
              exact hshell n
    _ = (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-r))) * ENNReal.ofReal (2 * c) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (shellS r) * ENNReal.ofReal (2 * c) := by
        rw [shellS, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_shell r hr)]
    _ = ENNReal.ofReal (2 * c * shellS r) := by
        rw [← ENNReal.ofReal_mul hS]
        ring_nf
set_option maxHeartbeats 2400000 in
theorem wt_le_one (u e r : ℝ) (he : 0 < e) (hr : 0 ≤ r) :
    0 ≤ (1 + |u| / e) ^ (-r) ∧ (1 + |u| / e) ^ (-r) ≤ 1 := by
  have h1 : 1 ≤ 1 + |u| / e := by
    have := div_nonneg (abs_nonneg u) he.le
    linarith
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)⟩
set_option maxHeartbeats 2400000 in
theorem cont_wt (e r : ℝ) (he : 0 < e) : Continuous (fun u : ℝ => (1 + |u| / e) ^ (-r)) := by
  apply Continuous.rpow_const
  · exact continuous_const.add (continuous_abs.div_const e)
  · intro u
    left
    have := div_nonneg (abs_nonneg u) he.le
    linarith
set_option maxHeartbeats 2400000 in
theorem w2 (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) (hf0 : ∀ s t, 0 ≤ f s t)
    (a D c r : ℝ) (ha : 0 < a) (hD : 0 < D) (hr : 1 < r)
    (hI : ∀ s u : ℝ, (∫ t in u..(u + a), f s t) ≤ c) :
    Integrable (fun p : ℝ × ℝ => f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ∧
    (∫ p : ℝ × ℝ, f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) ≤
      2 * c * shellS r * (2 * D * shellS r) := by
  have hc : 0 ≤ c :=
    le_trans (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf0 0 t)) (hI 0 0)
  have hS := shellS_nonneg r
  have hfs : ∀ s, Continuous (f s) := fun s => hf.comp (continuous_const.prodMk continuous_id)
  have hGc : Continuous (fun p : ℝ × ℝ =>
      f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
    (hf.mul ((cont_wt a r ha).comp continuous_snd)).mul ((cont_wt D r hD).comp continuous_fst)
  have hG0 : ∀ p : ℝ × ℝ, 0 ≤ f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r) := by
    intro p
    have := hf0 p.1 p.2
    positivity
  have hlin : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      (f p.1 p.2 * (1 + |p.2| / a) ^ (-r) * (1 + |p.1| / D) ^ (-r))) ≤
      ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hGc.measurable.ennreal_ofReal.aemeasurable]
    have hsw : ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) ≤ ENNReal.ofReal (2 * D * shellS r) := by
      have h := w1 (fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one) D D r hD hr
        (fun u => by rw [intervalIntegral.integral_const]; simp)
      simpa using h
    calc (∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
          (f (s, t).1 (s, t).2 * (1 + |(s, t).2| / a) ^ (-r) * (1 + |(s, t).1| / D) ^ (-r)))
        = ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (f s t * (1 + |t| / a) ^ (-r)) := by
          congr 1
          funext s
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext t
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only
          ring
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r)) * ENNReal.ofReal (2 * c * shellS r) := by
          apply lintegral_mono
          intro s
          dsimp only
          gcongr
          exact w1 (f s) (hfs s) (fun t => hf0 s t) a c r ha hr (hI s)
      _ = (∫⁻ s : ℝ, ENNReal.ofReal ((1 + |s| / D) ^ (-r))) * ENNReal.ofReal (2 * c * shellS r) :=
          lintegral_mul_const _ (cont_wt D r hD).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * D * shellS r) * ENNReal.ofReal (2 * c * shellS r) := by
          gcongr
      _ = ENNReal.ofReal (2 * c * shellS r * (2 * D * shellS r)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  constructor
  · exact ⟨hGc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hGc.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
end ArcIntTail802
end
section
namespace ArcIntTail802
open MeasureTheory
set_option maxHeartbeats 2400000 in
theorem iter_eq_prod' (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm
set_option maxHeartbeats 2400000 in
theorem tail_core (Q1 Q2 : ℝ → ℂ) (hQ1 : Continuous Q1) (hQ2 : Continuous Q2)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (P : ℝ) (hP : 0 < P)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF D L Rc r B : ℝ) (j : ℕ) (hD : 0 < D) (hL : 0 < L) (hRc : Rc = D * L) (hr : 1 < r)
    (hj : (j : ℝ) = 2 * r)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)))
    (hI : ∀ s u : ℝ, (∫ t in u..(u + P * D), ‖Q1 t‖ * ‖Q2 (s - t)‖) ≤ B) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) ∧
    Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0‖ ≤
      CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have ha : 0 < P * D := mul_pos hP hD
  have hr0 : 0 ≤ r := by linarith
  have hS := shellS_nonneg r
  have hLr : 0 ≤ L ^ (-r) := Real.rpow_nonneg hL.le _
  have hfc : Continuous (Function.uncurry (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖)) :=
    (hQ1.comp continuous_snd).norm.mul ((hQ2.comp (continuous_fst.sub continuous_snd)).norm)
  obtain ⟨hGi, hGb⟩ := w2 (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖) hfc
    (fun s t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (P * D) D B r ha hD hr hI
  have hW : ∀ u e : ℝ, 0 < e →
      (1 + |u| / e) ^ (-(j : ℝ)) = (1 + |u| / e) ^ (-r) * (1 + |u| / e) ^ (-r) := by
    intro u e he
    rw [← Real.rpow_add (by positivity), hj]
    congr 1
    ring
  have key : ∀ s t : ℝ, ‖F (t / P) s * Q1 t * Q2 (s - t) * ph s‖ ≤
      CF * (‖Q1 t‖ * ‖Q2 (s - t)‖) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) := by
    intro s t
    have h := hFb (t / P) s
    have e1 : |t / P| / D = |t| / (P * D) := by rw [abs_div, abs_of_pos hP, div_div]
    rw [e1, hW _ _ ha, hW _ _ hD] at h
    rw [norm_mul, norm_mul, norm_mul, hph1, mul_one]
    have h0 : 0 ≤ ‖Q1 t‖ * ‖Q2 (s - t)‖ := by positivity
    calc ‖F (t / P) s‖ * ‖Q1 t‖ * ‖Q2 (s - t)‖ = ‖F (t / P) s‖ * (‖Q1 t‖ * ‖Q2 (s - t)‖) := by ring
      _ ≤ CF * ((1 + |t| / (P * D)) ^ (-r) * (1 + |t| / (P * D)) ^ (-r)) *
            ((1 + |s| / D) ^ (-r) * (1 + |s| / D) ^ (-r)) * (‖Q1 t‖ * ‖Q2 (s - t)‖) :=
          mul_le_mul_of_nonneg_right h h0
      _ = _ := by ring
  have huv : ∀ s t : ℝ, 0 ≤ (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ∧
      (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ≤ 1 := by
    intro s t
    obtain ⟨u0, u1⟩ := wt_le_one t (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one s D r hD hr0
    exact ⟨mul_nonneg u0 v0, by nlinarith⟩
  have hdomG : ∀ p : ℝ × ℝ, ‖F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1‖ ≤
      CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨h0, h1⟩ := huv p.1 p.2
    have hk := key p.1 p.2
    have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
    calc _ ≤ _ := hk
      _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) *
            ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hf0 h0)
      _ = _ := by ring
  have hHc : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1) :=
      hF.comp ((continuous_snd.div_const P).prodMk continuous_fst)
    exact ((h1.mul (hQ1.comp continuous_snd)).mul
      (hQ2.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  have hHi : Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) :=
    Integrable.mono' (hGi.const_mul CF) hHc.aestronglyMeasurable (ae_of_all _ hdomG)
  have hTm : MeasurableSet {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|} :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hind : (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) = Set.indicator {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|}
        (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    funext p
    simp only [Set.indicator, Set.mem_setOf_eq]
  have hTi : Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) := by
    rw [hind]
    exact hHi.indicator hTm
  have tailpt : ∀ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
      F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ ≤
      CF * L ^ (-r) *
        (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨u0, u1⟩ := wt_le_one p.2 (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one p.1 D r hD hr0
    by_cases hp : Rc < |p.1| ∨ P * Rc < |p.2|
    · rw [if_pos hp]
      have hUV : (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) := by
        rcases hp with h | h
        · have hL' : L ≤ 1 + |p.1| / D := by
            rw [hRc] at h
            have h2 : L < |p.1| / D := by
              rw [lt_div_iff₀ hD]
              linarith [mul_comm D L]
            linarith
          have hv : (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ 1 * L ^ (-r) := mul_le_mul u1 hv v0 zero_le_one
            _ = L ^ (-r) := one_mul _
        · have hL' : L ≤ 1 + |p.2| / (P * D) := by
            rw [hRc] at h
            have h2 : L < |p.2| / (P * D) := by
              rw [lt_div_iff₀ ha]
              have e : L * (P * D) = P * (D * L) := by ring
              linarith
            linarith
          have hu : (1 + |p.2| / (P * D)) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ L ^ (-r) * 1 := mul_le_mul hu v1 v0 hLr
            _ = L ^ (-r) := mul_one _
      have hk := key p.1 p.2
      have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
      have h0 := mul_nonneg u0 v0
      calc _ ≤ _ := hk
        _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) * L ^ (-r) *
              ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV hf0) h0
        _ = _ := by ring
    · rw [if_neg hp, norm_zero]
      have : 0 ≤ ‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ := by positivity
      positivity
  refine ⟨hHi, hTi, ?_⟩
  rw [iter_eq_prod' (fun s t : ℝ =>
    if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0) hTi]
  calc ‖∫ p : ℝ × ℝ, (if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖
      ≤ ∫ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, CF * L ^ (-r) *
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_mono hTi.norm (hGi.const_mul (CF * L ^ (-r))) tailpt
    _ = CF * L ^ (-r) * ∫ p : ℝ × ℝ,
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_const_mul _ _
    _ ≤ CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) :=
        mul_le_mul_of_nonneg_left hGb (mul_nonneg hCF hLr)
end ArcIntTail802
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem norm_moebius_le (r : ℕ) : ‖((ArithmeticFunction.moebius r : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
set_option maxHeartbeats 2400000 in
theorem adm_support_bound (x κ M : ℝ) (α : ℤ → ℂ) (hM : 0 ≤ M) (h : Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧ (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  obtain ⟨v, M1, M2, g0, _hv, hM1, _hM12, hM2, hg0, hα⟩ := h
  constructor
  · intro m hm
    rw [hα m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hc.1, le_trans hc.2 hM2⟩
    · rw [if_neg hc] at hm
      exact absurd rfl hm
  · intro m
    rw [hα m]
    split_ifs with hc hc2
    · have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt hM (lt_of_le_of_lt hM1 hc.1)
      rw [norm_mul, norm_mul, norm_mul, norm_one, mul_one]
      have e1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [← Complex.ofReal_intCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
        simp
      rw [e1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hg0 _) (norm_moebius_le _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [norm_mul, norm_mul, norm_mul, norm_zero, mul_zero]
      exact zero_le_one
    · rw [norm_zero]
      exact zero_le_one
set_option maxHeartbeats 2400000 in
theorem qp_sq_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2 ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
        ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
  have hB := hBl η0 hη hsupp X Y μ ρ hY hρ t
  have e : Qp X Y η0 μ ρ M N q s0 χm χk α β t =
      Bl X Y η0 μ ρ t * (Mal M q s0 χm α t * Nbe N q χk β t) := by
    unfold Qp
    ring
  rw [e, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr
set_option maxHeartbeats 2400000 in
theorem qp_int_le (hBl : ArcsFold.ArcsMJ.BlSup) (X : Data) (Y : ℝ) (hY : 0 < Y) (η0 : ℝ → ℝ) (hη : Continuous η0)
    (hsupp : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) (μ : ℝ) (ρ : ℕ → ℂ) (hρ : ∀ p : ℕ, ‖ρ p‖ ≤ 1)
    (M N : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (T0 T Bmv : ℝ)
    (hT : 0 ≤ T)
    (hMv : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤ Bmv) :
    (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv := by
  have hc1 : Continuous (fun t => ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) :=
    (cont_Qp X Y η0 μ ρ M N q s0 χm χk α β).norm.pow 2
  have hMal : Continuous (Mal M q s0 χm α) := by
    unfold Mal
    exact continuous_const.mul (cont_dpoly _ _)
  have hNbe : Continuous (Nbe N q χk β) := by
    unfold Nbe
    exact continuous_const.mul (cont_dpoly _ _)
  have hc2 : Continuous (fun t => (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hMal.mul hNbe).norm.pow 2)
  calc (∫ t in T0..(T0 + T), ‖Qp X Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2)
      ≤ ∫ t in T0..(T0 + T), (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)
          (fun t _ => qp_sq_le hBl X Y hY η0 hη hsupp μ ρ hρ M N q s0 χm χk α β t)
    _ = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          ∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * Bmv :=
        mul_le_mul_of_nonneg_left hMv (by positivity)
set_option maxHeartbeats 2400000 in
theorem interval_bound (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (c H s1 s2 : ℝ)
    (hH : 0 < H) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (hfI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖f t‖ ^ 2) ≤ c / s1 * (1 + T / H))
    (hgI : ∀ T0 T : ℝ, 0 ≤ T → (∫ t in T0..(T0 + T), ‖g t‖ ^ 2) ≤ c / s2 * (1 + T / H))
    (s a l : ℝ) (hl : 0 ≤ l) :
    (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖) ≤ c / Real.sqrt (s1 * s2) * (1 + l / H) := by
  set lam : ℝ := Real.sqrt s1 / Real.sqrt s2 with hlam
  have hq1 : 0 < Real.sqrt s1 := Real.sqrt_pos.2 hs1
  have hq2 : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hl0 : 0 < lam := div_pos hq1 hq2
  have i1 : IntervalIntegrable (fun t => ‖f t‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖f t‖ ^ 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g (s - t)‖ ^ 2) MeasureTheory.volume a (a + l) :=
    (by fun_prop : Continuous (fun t => ‖g (s - t)‖ ^ 2)).intervalIntegrable _ _
  have hshift : (∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) =
      ∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => ‖g u‖ ^ 2) s]
    congr 1 <;> ring
  have hH1 : 0 ≤ 1 + l / H := by
    have := div_nonneg hl hH.le
    linarith
  calc (∫ t in a..(a + l), ‖f t‖ * ‖g (s - t)‖)
      ≤ ∫ t in a..(a + l), (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact (by fun_prop : Continuous (fun t => ‖f t‖ * ‖g (s - t)‖)).intervalIntegrable _ _
        · exact (by fun_prop : Continuous (fun t =>
            (lam * ‖f t‖ ^ 2 + lam⁻¹ * ‖g (s - t)‖ ^ 2) / 2)).intervalIntegrable _ _
        · intro t _
          exact amgm lam ‖f t‖ ‖g (s - t)‖ hl0
    _ = (lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
          lam⁻¹ * ∫ t in a..(a + l), ‖g (s - t)‖ ^ 2) / 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (i1.const_mul lam) (i2.const_mul lam⁻¹),
          intervalIntegral.integral_div]
    _ ≤ (lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H))) / 2 := by
        rw [hshift]
        have e1 := hfI a l hl
        have e2 := hgI (s - a - l) l hl
        have hli : 0 < lam⁻¹ := inv_pos.2 hl0
        have : lam * (∫ t in a..(a + l), ‖f t‖ ^ 2) +
            lam⁻¹ * (∫ t in (s - a - l)..((s - a - l) + l), ‖g t‖ ^ 2) ≤
            lam * (c / s1 * (1 + l / H)) + lam⁻¹ * (c / s2 * (1 + l / H)) := by
          nlinarith
        linarith
    _ = c / Real.sqrt (s1 * s2) * (1 + l / H) := by
        rw [hlam, Real.sqrt_mul hs1.le]
        field_simp
        simp only [Real.sq_sqrt hs1.le, Real.sq_sqrt hs2.le]
        ring
end ArcIntFold811
end
section
namespace ArcIntFold811
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ ArcIntTail802 Complex MeasureTheory
set_option maxHeartbeats 2400000 in
theorem arcIntTail : ArcsFold.ArcsMJ.ArcIntTail := by
  intro hBl hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA
    hcY hcX hv0 j hj4 hjA
  obtain ⟨Kv, xv, hKv⟩ := hMv C cX hC hcX
  refine ⟨0, fun Cflat _ => ?_⟩
  refine ⟨8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
    max Kv 1, max xv (Real.exp 1), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  have hxe : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log x := by linarith
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hP : 0 < M * N := by positivity
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hY0 : 0 < k.Y := by linarith
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hD1 : 1 ≤ Real.log x ^ Bd := Real.one_le_rpow hL1 hBd.le
  have hD0 : 0 < Real.log x ^ Bd := by linarith
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 < (j : ℝ) / 2 := by linarith
  have hj : (j : ℝ) = 2 * ((j : ℝ) / 2) := by ring
  have hSη : 0 ≤ sSup (Set.range (fun y : ℝ => |η0 y|)) :=
    Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  have hKv1 : 1 ≤ max Kv 1 := le_max_right _ _
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      (max Kv 1 * Real.log x ^ (2 * C + 4)) := ⟨_, rfl⟩
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → 1 ≤ s0 → Adm x κ M α →
      (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
      ∀ T0 T : ℝ, 0 ≤ T →
        (∫ t in T0..(T0 + T), ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
          c0 / (s0 : ℝ) * (1 + T / (M * N)) := by
    intro μ ρ s0 χm χk α β hρ hs0 hα hβ hβ' T0 T hT
    have hs0R : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hαs, hαn⟩ := ArcIntFold811.adm_support_bound x κ M α (by linarith) hα
    have hmv := hKv x (le_of_max_le_left hx) M N T0 T q s0 χm χk α β hs0 hMx hNx hMN hT
      hαs hαn hβ hβ'
    have hw0 : 0 ≤ Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by positivity
    have hmv' : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
      refine le_trans hmv ?_
      have e1 : Kv * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          Kv * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      have e2 : max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          max Kv 1 * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
    have hq := ArcIntFold811.qp_int_le hBl X k.Y hY0 η0 hη0.continuous hsupp μ ρ hρ M N q s0 χm χk α β
      T0 T _ hT hmv'
    refine le_trans hq (le_of_eq ?_)
    rw [hc0]
    ring
  have hI : ∀ s u : ℝ, (∫ t in u..(u + M * N * Real.log x ^ Bd),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ *
        ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t)‖) ≤
      c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd) := by
    intro s u
    have h := ArcIntFold811.interval_bound (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
      (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
      (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
      c0 (M * N) s1 s2 hP hs1R hs2R
      (hsq μ1 ρ1 s1 χm1 χk1 α1 β1 hρ1 hs1 hα1 hβ1 hβ1')
      (hsq μ2 ρ2 s2 χm2 χk2 α2 β2 hρ2 hs2 hα2 hβ2 hβ2') s u (M * N * Real.log x ^ Bd)
      (by positivity)
    have e : M * N * Real.log x ^ Bd / (M * N) = Real.log x ^ Bd := by
      field_simp
    rw [e] at h
    exact h
  intro H Rcut
  have hRc : Rcut = Real.log x ^ Bd * Real.log x := by
    show Real.log x ^ (Bd + 1) = Real.log x ^ Bd * Real.log x
    rw [Real.rpow_add hL0, Real.rpow_one]
  have core := tail_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
    F hF (M * N) hP (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (ArcIntFold811.cont_phase _ hZ) (ArcIntFold811.norm_phase _ hZ) CF (Real.log x ^ Bd) (Real.log x)
    Rcut ((j : ℝ) / 2) (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) j
    hD0 hL0 hRc hr hj hFb hI
  refine ⟨core.1, core.2.1, le_trans core.2.2 ?_⟩
  have hS := shellS_nonneg ((j : ℝ) / 2)
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hE : Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
      (Real.log x ^ Bd * Real.log x ^ Bd) ≤ Real.log x ^ (-A) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hDD : (1 + Real.log x ^ Bd) * Real.log x ^ Bd ≤
      2 * (Real.log x ^ Bd * Real.log x ^ Bd) := by nlinarith
  have hpos : 0 ≤ Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
  have hsq0 : 0 < Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := Real.sqrt_pos.2 (mul_pos hs1R hs2R)
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = 4 * shellS ((j : ℝ) / 2) ^ 2 * CF *
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * max Kv 1 /
        Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  calc CF * Real.log x ^ (-((j : ℝ) / 2)) *
        (2 * (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) *
          shellS ((j : ℝ) / 2) * (2 * Real.log x ^ Bd * shellS ((j : ℝ) / 2)))
      = Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          ((1 + Real.log x ^ Bd) * Real.log x ^ Bd)) := by
        rw [hZdef, hc0]
        ring
    _ ≤ Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (2 * (Real.log x ^ Bd * Real.log x ^ Bd))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDD hpos) hZ0
    _ = Z * (2 * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (Real.log x ^ Bd * Real.log x ^ Bd))) := by ring
    _ ≤ Z * (2 * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left (by linarith) hZ0
    _ = 8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          max Kv 1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
        rw [hZdef]
        ring
end ArcIntFold811
end
section
namespace AuditAR
set_option maxHeartbeats 2400000 in
theorem n75 : ArcsFold.ArcsMJ.GHat := FoldGHat810.ghat
set_option maxHeartbeats 2400000 in
theorem n76 : ArcsFold.ArcsMJ.BlFactor := FoldProof810.blFactor
set_option maxHeartbeats 2400000 in
theorem n78 : ArcsFold.ArcsMJ.Pieces := FoldProof810.pieces
set_option maxHeartbeats 2400000 in
theorem n83 : ArcsFold.ArcsMJ.ArcL2BAssembly := FoldAssembly810.assembly
set_option maxHeartbeats 2400000 in
theorem n70 : ArcsFold.ArcsMJ.ArcL2B := FoldRoot810.arcl2b_of n75 n76 n78 n83
set_option maxHeartbeats 2400000 in
theorem n79 : ArcsFold.ArcsMJ.KDeriv := FoldKerMixed806.kDeriv
set_option maxHeartbeats 2400000 in
theorem n84 : ArcsFold.ArcsMJ.KerInvAssembly := FoldKerGate806.assembly
set_option maxHeartbeats 2400000 in
theorem n87 : ArcsFold.ArcsMJ.ArcIntAssembly := ArcIntFold811.arcIntAssembly
set_option maxHeartbeats 2400000 in
theorem n77 : ArcsFold.ArcsMJ.BlSup := FoldSup810.blSup
set_option maxHeartbeats 2400000 in
theorem n80 : ArcsFold.ArcsMJ.ArcIntTail := ArcIntFold811.arcIntTail
set_option maxHeartbeats 2400000 in
theorem n81 : ArcsFold.ArcsMJ.ArcIntMain := ArcIntFold811.arcIntMain
set_option maxHeartbeats 2400000 in
theorem n71 : ArcsFold.ArcsMJ.ArcInt := ArcIntRoot824.arcInt_of_parts n87 n77 n80 n81
set_option maxHeartbeats 2400000 in
theorem n88 : ArcsFold.ArcsMJ.FitAssembly := FoldFit810.fitAssembly
set_option maxHeartbeats 2400000 in
theorem n82 : ArcsFold.ArcsMJ.ArcIntFit := FoldFitRoot806.fit_of n79 n84 n88
end AuditAR
end
section
namespace ArcsMS
open Complex Finset
noncomputable def RZ (Z : ℝ) (d : ℕ) : ℝ :=
  if ∀ p ∈ d.primeFactors, Z < (p : ℝ) then 1 else 0
def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)
def MellinBody : Prop :=
  ∀ δ B C κ A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < κ → κ < 1 → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → D ≤ 2 * x → ∀ a b : ℝ, D ≤ a → b ≤ 2 * D →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (RZ (Real.exp (Real.log x ^ (1 - κ))) d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * D * Real.log x ^ (-A)
end ArcsMS
end
section
namespace ArcsMS
def Mellin : Prop := MsttBody → MellinBody
end ArcsMS
end
section
namespace ArcsMV
noncomputable def dpoly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
noncomputable def Ps (P : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((P : ℂ))⁻¹ * ∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)
end ArcsMV
end
section
namespace ArcsMV
def MV : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ), 0 ≤ T →
    (∫ t in T0..(T0 + T), ‖dpoly N a t‖ ^ 2) ≤
      (T + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
def MVpts : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (T0 T : ℝ) (pts : Finset ℝ), 0 ≤ T →
    (∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T) →
    (∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) →
    (∑ t ∈ pts, ‖dpoly N a t‖ ^ 2) ≤
      (T + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
def SparseCount : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (S : Finset ℤ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (S.card : ℝ) ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)
end ArcsMV
end
section
namespace ArcsZS
open ArcsMV
def FordZeta : Prop :=
  ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      76.2 * t ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)
def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))
end ArcsZS
end
section
namespace ArcsZS
open ArcsMV
def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0
def Z : Prop := FordZeta → ZBody
def S2Body : Prop :=
  ∀ (cz Cz x1 : ℝ), 0 < cz → ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (As B ϑ Cb Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 0 ≤ Cb → 0 < cX →
    1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X P u N' : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (β : ℕ → ℂ) (S : Finset ℤ) (τ : ℤ → ℝ),
        0 < X → X ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
        (∀ p : ℕ, ‖v p‖ ≤ 1) →
        x ^ (1 / 6 : ℝ) ≤ N' →
        (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
        (∀ k : ℕ, ‖β k‖ ≤ Real.log x ^ Cb) →
        (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ X * Real.log x ^ B ∧
          Real.log x ^ (-As) < ‖Ps P Pset v (t + u)‖) →
        (∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1) →
        (∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) ≤ K * Real.log x ^ (2 * Cb + 1)
def S2 : Prop := SparseCount → S2Body
end ArcsZS
end
section
namespace ArcsAL
open Complex
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t
end ArcsAL
end
section
namespace ArcsAL
open ArcsMV
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))
def MvMaj : Prop := MV → MvMajBody
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)
def ArcL2 : Prop := ArcsZS.ZBody → ArcsZS.S2Body → ArcsMS.MellinBody → MV → ArcL2Body
end ArcsAL
end
section
namespace ArcsALPlan
open ArcsMV ArcsAL
def Tau2 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤
      T * (1 + Real.log T) ^ 3
def CoefBound : Prop :=
  ∀ C x M N : ℝ, 0 ≤ C → 1 ≤ Real.log x → 0 < M → 0 < N →
    ∀ (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
      (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      let a : ℕ → ℂ := fun n => ((M * N : ℝ) : ℂ)⁻¹ *
        ∑ m ∈ n.divisors,
          if s0 ∣ m ∧ Nat.Coprime (m / s0) q then
            α (m : ℤ) * χm (m / s0 : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0
      (∀ t : ℝ, Mal M q s0 χm α t * Nbe N q χk β t = dpoly ⌊4 * (M * N)⌋₊ a t) ∧
      ∀ n : ℕ, ‖a n‖ ≤
        if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N)
        else 0
def MvMajFromCoef : Prop := CoefBound → Tau2 → MV → MvMajBody
def AdmBounds : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)
def MalPointEstimate : Prop :=
  ∀ Bq A κ : ℝ, 0 < Bq → 0 < A → 0 < κ → κ < 1 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M t : ℝ) (q s0 : ℕ) (χm : DirichletCharacter ℂ q) (α : ℤ → ℂ),
        0 < M → M ≤ 2 * x →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) → Adm x κ M α → |t| ≤ x ^ (2 : ℝ) →
        ‖Mal M q s0 χm α t‖ ≤ K * Real.log x ^ (1 - A) / (s0 : ℝ)
def MalPoint : Prop := ArcsMS.MellinBody → MalPointEstimate
def SmallPartEstimate : Prop :=
  ∀ As Bt C cX : ℝ, 0 < As → 0 < Bt → 0 ≤ C → 0 < cX →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
        (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
        1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
        (∀ m : ℤ, ‖α m‖ ≤ 1) →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
        (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            if ‖Ps P Pset w (t + u)‖ ≤ Real.log x ^ (-As) then
              ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
            else 0) ≤ K * Real.log x ^ (-2 * As + 2 * C + 4 + Bt) / (s0 : ℝ)
def SmallPart : Prop := MvMajBody → SmallPartEstimate
def SparsePartEstimate : Prop :=
  ∀ cz Cz x1 : ℝ, 0 < cz → ArcsZS.ZAt (1 / 6) 2 cz Cz x1 →
    ∀ As A Bq Bt C κ ϑ cX : ℝ,
      0 < As → 0 < A → 0 < Bq → 0 < Bt → 0 ≤ C → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 → 0 < cX →
      ∀ Cflat : ℝ, 1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
        ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
            (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
            1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
            1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
            (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
            (∀ p : ℕ, ‖w p‖ ≤ 1) → Adm x κ M α →
            (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
            (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
            (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
                if Real.log x ^ (-As) < ‖Ps P Pset w (t + u)‖ then
                  ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
                else 0) ≤ K * Real.log x ^ (3 - 2 * A + 2 * C) / (s0 : ℝ) ^ 2
def SparsePart : Prop := ArcsZS.S2Body → MalPointEstimate → SparsePartEstimate
def BandSplit : Prop :=
  ∀ (R h M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
    (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ), 0 ≤ R →
    (∫ t in (-R)..R,
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) =
      (∫ t in (-R)..R, if ‖Ps P Pset w (t + u)‖ ≤ h then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0) +
      (∫ t in (-R)..R, if h < ‖Ps P Pset w (t + u)‖ then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)
def ArcL2FromParts : Prop :=
  AdmBounds → SmallPartEstimate → SparsePartEstimate → BandSplit → ArcsZS.ZBody → ArcL2Body
end ArcsALPlan
end
section
namespace ArcsALAdm766
open Complex
set_option maxHeartbeats 2400000 in
theorem allBounds766 (x κ M : ℝ) (α : ℤ → ℂ) (hα : ArcsAL.Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  rcases hα with ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg0, hformula⟩
  have hM : 0 ≤ M := by linarith
  constructor
  · intro m hm
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hw.1, hw.2.trans hM2⟩
    · have hz : α m = 0 := by rw [hformula m, if_neg hw]
      exact (hm hz).elim
  · intro m
    rw [hformula m]
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [if_pos hw]
      have hm : 0 < (m : ℝ) := lt_of_le_of_lt (hM.trans hM1) hw.1
      have hphase : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
        simp
      have hmob : ‖((ArithmeticFunction.moebius
          (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        have hh := ArithmeticFunction.abs_moebius_le_one
          (n := ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)
        rw [Complex.norm_intCast]
        exact_mod_cast hh
      split_ifs
      · simp only [mul_one, norm_mul, hphase, one_mul]
        exact mul_le_one₀ (hg0 _) (norm_nonneg _) hmob
      · simp
    · rw [if_neg hw]
      simp
set_option maxHeartbeats 2400000 in
theorem admBounds766 : ArcsALPlan.AdmBounds := by
  intro x κ M α _ hα
  exact allBounds766 x κ M α hα
end ArcsALAdm766
end
section
namespace Audit770Band
open ArcsMV ArcsAL MeasureTheory
set_option maxHeartbeats 2400000 in
lemma norm_nat_cpow_le_one (n : ℕ) (s : ℝ) : ‖(n : ℂ) ^ ((s : ℂ) * Complex.I)‖ ≤ 1 := by
  have h := Complex.norm_cpow_le (n : ℂ) ((s : ℂ) * Complex.I)
  simpa [Complex.natCast_arg] using h
set_option maxHeartbeats 2400000 in
lemma norm_dpoly_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖dpoly N a t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  unfold dpoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one n t)
set_option maxHeartbeats 2400000 in
lemma norm_Ps_le (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    ‖Ps P Pset w t‖ ≤ ‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖ := by
  unfold Ps
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one p t)
set_option maxHeartbeats 2400000 in
lemma measurable_dpoly (N : ℕ) (a : ℕ → ℂ) : Measurable (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  fun_prop
set_option maxHeartbeats 2400000 in
lemma measurable_Ps (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (u : ℝ) :
    Measurable (fun t : ℝ => Ps P Pset w (t + u)) := by
  unfold Ps
  fun_prop
set_option maxHeartbeats 2400000 in
lemma split_aux (R h : ℝ) (G F : ℝ → ℝ) (hG : Measurable G) (hF : Measurable F) (B : ℝ)
    (hB : ∀ t, ‖F t‖ ≤ B) :
    (∫ t in (-R)..R, F t) =
      (∫ t in (-R)..R, if G t ≤ h then F t else 0) + (∫ t in (-R)..R, if h < G t then F t else 0) := by
  have hi1 : IntervalIntegrable (fun t => if G t ≤ h then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_le hG measurable_const) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  have hi2 : IntervalIntegrable (fun t => if h < G t then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const hG) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  rw [← intervalIntegral.integral_add hi1 hi2]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases hc : G t ≤ h
  · simp [hc, not_lt.mpr hc]
  · simp [hc, lt_of_not_ge hc]
set_option maxHeartbeats 2400000 in
theorem bandSplit : ArcsALPlan.BandSplit := by
  intro R h M N P u q s0 χm χk Pset w α β _hR
  have hMal : Measurable (fun t : ℝ => Mal M q s0 χm α t) := by
    unfold Mal
    exact (measurable_dpoly _ _).const_mul _
  have hNbe : Measurable (fun t : ℝ => Nbe N q χk β t) := by
    unfold Nbe
    exact (measurable_dpoly _ _).const_mul _
  have hPs := measurable_Ps P Pset w u
  refine split_aux R h (fun t => ‖Ps P Pset w (t + u)‖)
    (fun t => ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2)
    hPs.norm (((hPs.norm.pow_const 2).mul (hMal.norm.pow_const 2)).mul (hNbe.norm.pow_const 2))
    ((‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖) ^ 2 *
      (‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖) ^ 2 *
      (‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖) ^ 2) ?_
  intro t
  have b1 := norm_Ps_le P Pset w (t + u)
  have b2 : ‖Mal M q s0 χm α t‖ ≤ ‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖ := by
    unfold Mal
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  have b3 : ‖Nbe N q χk β t‖ ≤ ‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖ := by
    unfold Nbe
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
end Audit770Band
end
section
namespace CoefProof771
open Finset ArcsMV ArcsAL
set_option maxHeartbeats 2400000 in
theorem regroup771 (A B K : ℕ) (hAB : A * B ≤ K) (h : ℕ → ℕ → ℂ)
    (hs : ∀ m k, h m k ≠ 0 → m ≤ A ∧ k ≤ B) :
    (∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B, h m k) =
      ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors, h m (n / m) := by
  classical
  symm
  simp_rw [← Nat.sum_divisorsAntidiagonal h]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  apply Finset.sum_bij_ne_zero (fun a _ _ => a.2)
  · intro a ha hz
    obtain ⟨han, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hmul, hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hap
    have hp : a.2.1 ≠ 0 ∧ a.2.2 ≠ 0 := mul_ne_zero_iff.mp (hmul.symm ▸ hnz)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).1⟩,
      Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).2⟩⟩
  · intro a ha hza b hb hzb hab
    obtain ⟨_, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_, hbp⟩ := Finset.mem_sigma.mp hb
    have he : a.1 = b.1 := by
      calc
        a.1 = a.2.1 * a.2.2 := (Nat.mem_divisorsAntidiagonal.mp hap).1.symm
        _ = b.2.1 * b.2.2 := by rw [hab]
        _ = b.1 := (Nat.mem_divisorsAntidiagonal.mp hbp).1
    exact Sigma.ext he (by simpa using hab)
  · intro b hb hz
    obtain ⟨hm, hk⟩ := Finset.mem_product.mp hb
    obtain ⟨hmpos, hmA⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hkpos, hkB⟩ := Finset.mem_Icc.mp hk
    have hp : b.1 * b.2 ≠ 0 := mul_ne_zero (by omega) (by omega)
    refine ⟨⟨b.1 * b.2, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hz, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp, (Nat.mul_le_mul hmA hkB).trans hAB⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp⟩
  · intro a ha hz
    rfl
set_option maxHeartbeats 2400000 in
theorem polyProduct771 (A B K : ℕ) (hAB : A * B ≤ K) (f g : ℕ → ℂ)
    (hf : ∀ m, f m ≠ 0 → m ≤ A) (hg : ∀ k, g k ≠ 0 → k ≤ B) (t : ℝ) :
    dpoly A f t * dpoly B g t =
      dpoly K (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
  classical
  unfold dpoly
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B,
        (f m * g k) * ((m * k : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    _ = ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors,
        (f m * g (n / m)) * ((m * (n / m) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply regroup771 A B K hAB
      intro m k hmk
      have hfg : f m * g k ≠ 0 := (mul_ne_zero_iff.mp hmk).1
      exact ⟨hf m (mul_ne_zero_iff.mp hfg).1, hg k (mul_ne_zero_iff.mp hfg).2⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
set_option maxHeartbeats 2400000 in
theorem cardDivisible771 (n s : ℕ) (hs : 0 < s) (hsn : s ∣ n) :
    (n.divisors.filter (fun m => s ∣ m)).card ≤ (n / s).divisors.card := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  apply Finset.card_le_card_of_injOn (fun m => m / s)
  · intro m hm
    obtain ⟨hmd, hsm⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hsm (Nat.dvd_of_mem_divisors hmd),
      (Nat.div_ne_zero_iff_of_dvd hsn).mpr ⟨hn, hs.ne'⟩⟩
  · intro m hm k hk hmk
    change m / s = k / s at hmk
    have hsm := (Finset.mem_filter.mp hm).2
    have hsk := (Finset.mem_filter.mp hk).2
    calc
      m = (m / s) * s := (Nat.div_mul_cancel hsm).symm
      _ = (k / s) * s := by rw [hmk]
      _ = k := Nat.div_mul_cancel hsk
set_option maxHeartbeats 2400000 in
theorem normConvolution771 (R : ℝ) (hR : 0 ≤ R) (q s n : ℕ) (hs : 0 < s)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hα : ∀ m : ℤ, ‖α m‖ ≤ 1) (hβ : ∀ k : ℤ, ‖β k‖ ≤ R) :
    ‖∑ m ∈ n.divisors,
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
      else 0‖ ≤ if s ∣ n then R * ((n / s).divisors.card : ℝ) else 0 := by
  classical
  by_cases hsn : s ∣ n
  · rw [if_pos hsn]
    calc
      _ ≤ ∑ m ∈ n.divisors, ‖if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ n.divisors, if s ∣ m then R else 0 := by
        apply Finset.sum_le_sum
        intro m hm
        by_cases hsm : s ∣ m
        · rw [if_pos hsm]
          by_cases hcop : Nat.Coprime (m / s) q
          · rw [if_pos ⟨hsm, hcop⟩]
            simp only [norm_mul]
            calc
              _ ≤ 1 * 1 * R * 1 := by
                gcongr
                · exact hα _
                · exact χm.norm_le_one _
                · exact hβ _
                · exact χk.norm_le_one _
              _ = R := by ring
          · simp [hcop, hR]
        · simp [hsm]
      _ = ((n.divisors.filter (fun m => s ∣ m)).card : ℝ) * R := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ((n / s).divisors.card : ℝ) * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cardDivisible771 n s hs hsn) hR
      _ = R * ((n / s).divisors.card : ℝ) := mul_comm _ _
  · rw [if_neg hsn]
    have hz : (∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hsm : ¬s ∣ m := fun h => hsn (h.trans (Nat.dvd_of_mem_divisors hm))
      simp [hsm]
    rw [hz, norm_zero]
set_option maxHeartbeats 2400000 in
theorem coefBound771 : ArcsALPlan.CoefBound := by
  classical
  intro C x M N hC hx hM hN q s χm χk α β hs hαs hα hβs hβ
  let f : ℕ → ℂ := fun m =>
    if s ∣ m ∧ Nat.Coprime (m / s) q then α (m : ℤ) * χm (m / s : ℕ) else 0
  let g : ℕ → ℂ := fun k => β (k : ℤ) * χk k
  have hf : ∀ m, f m ≠ 0 → m ≤ ⌊2 * M⌋₊ := by
    intro m hm
    have ham : α (m : ℤ) ≠ 0 := by
      intro hz
      simp [f, hz] at hm
    exact Nat.le_floor (by simpa using (hαs (m : ℤ) ham).2)
  have hg : ∀ k, g k ≠ 0 → k ≤ ⌊2 * N⌋₊ := by
    intro k hk
    have hbk : β (k : ℤ) ≠ 0 := by
      intro hz
      simp [g, hz] at hk
    exact Nat.le_floor (by simpa using (hβs (k : ℤ) hbk).2)
  have hAB : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ ⌊4 * (M * N)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      (⌊2 * M⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) ≤ (2 * M) * (2 * N) :=
        mul_le_mul (Nat.floor_le (by positivity : 0 ≤ 2 * M))
          (Nat.floor_le (by positivity : 0 ≤ 2 * N)) (by positivity) (by positivity)
      _ = 4 * (M * N) := by ring
  have hfg (m k : ℕ) : f m * g k =
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β (k : ℤ) * χk k else 0 := by
    dsimp [f, g]
    split_ifs <;> ring
  have hconv (n : ℕ) : (∑ m ∈ n.divisors, f m * g (n / m)) =
      ∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    exact hfg m (n / m)
  constructor
  · intro t
    change ((M : ℂ)⁻¹ * dpoly ⌊2 * M⌋₊ f t) *
      ((N : ℂ)⁻¹ * dpoly ⌊2 * N⌋₊ g t) = _
    calc
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          (dpoly ⌊2 * M⌋₊ f t * dpoly ⌊2 * N⌋₊ g t) := by
        push_cast
        rw [mul_inv]
        ring
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          dpoly ⌊4 * (M * N)⌋₊ (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
        rw [polyProduct771 _ _ _ hAB f g hf hg t]
      _ = _ := by
        simp only [dpoly, Finset.mul_sum, ← mul_assoc, hconv]
  · intro n
    change ‖((M * N : ℝ) : ℂ)⁻¹ * _‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hM hN)]
    have hb := normConvolution771 (Real.log x ^ C) (le_trans (norm_nonneg (β 0)) (hβ 0)) q s n
      (by omega) χm χk α β hα hβ
    by_cases hsn : s ∣ n
    · rw [if_pos hsn] at hb ⊢
      calc
        _ ≤ (M * N)⁻¹ * (Real.log x ^ C * ((n / s).divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · rw [if_neg hsn] at hb ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hb
end CoefProof771
end
section
namespace Audit770FromParts
open ArcsMV ArcsAL ArcsALPlan
set_option maxHeartbeats 2400000 in
theorem fromParts : ArcsALPlan.ArcL2FromParts := by
  intro hAdm hSmall hSparse hBand hZ
  intro Bq Bt C Ad κ ϑ cX hBq hBt hC hAd hκ hκ1 hϑ hϑ1 hcX
  obtain ⟨cz, Cz, x1, hcz, hZAt⟩ := hZ (1 / 6) 2 (by norm_num) (by norm_num)
  obtain ⟨As, hAs_def⟩ : ∃ As : ℝ, As = Ad + C + 2 + Bt / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = Ad + C + 3 / 2 := ⟨_, rfl⟩
  have hAs : 0 < As := by rw [hAs_def]; linarith
  have hA : 0 < A := by rw [hA_def]; linarith
  refine ⟨max 1 (6 * (2 * As + 2) / cz), ?_⟩
  intro Cflat hCflat
  have hC1 : 1 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC2 : 6 * (2 * As + 2) / cz ≤ Cflat := le_trans (le_max_right _ _) hCflat
  obtain ⟨K1, x01, hK1, hx01, hS⟩ := hSmall As Bt C cX hAs hBt hC hcX
  obtain ⟨K2, x02, hK2, hx02, hP⟩ :=
    hSparse cz Cz x1 hcz hZAt As A Bq Bt C κ ϑ cX hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hC1 hC2
  refine ⟨K1 + K2, max x01 x02, ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα hβ1 hβ2
  have hx1 : x01 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x02 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hMpos hα
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hR : 0 ≤ M * N * Real.log x ^ Bt := by
    have := Real.rpow_nonneg hlog Bt
    positivity
  rw [hBand (M * N * Real.log x ^ Bt) (Real.log x ^ (-As)) M N P u q s0 χm χk Pset w α β hR]
  have h1 := hS x hx1 M N P u q s0 χm χk Pset w α β hs01 hM hN hMN hαs hαb hβ1 hβ2
  have h2 := hP x hx2 M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα
    hβ1 hβ2
  have e1 : (-2 : ℝ) * As + 2 * C + 4 + Bt = -(2 * Ad) := by rw [hAs_def]; ring
  have e2 : (3 : ℝ) - 2 * A + 2 * C = -(2 * Ad) := by rw [hA_def]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hs0 : (1 : ℝ) ≤ s0 := by exact_mod_cast hs01
  have hL : 0 ≤ Real.log x ^ (-(2 * Ad)) := Real.rpow_nonneg hlog _
  have h3 : K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 ≤ K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hK2 hL) (by linarith) (by nlinarith)
  calc _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by linarith
    _ = (K1 + K2) * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by ring
end Audit770FromParts
end
section
namespace MalWork773
open ArcsAL Complex Finset
set_option maxHeartbeats 2400000 in
lemma filt_pos (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = f p := by
  rw [Finsupp.filter_apply, if_pos h]
set_option maxHeartbeats 2400000 in
lemma filt_neg (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = 0 := by
  rw [Finsupp.filter_apply, if_neg h]
set_option maxHeartbeats 2400000 in
lemma sPart_eq_prod (Z : ℝ) (n : ℕ) :
    sPart Z n = (n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z)).prod (fun p k => p ^ k) := by
  unfold sPart Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos Z _ p (Finset.mem_filter.mp hp).2]
set_option maxHeartbeats 2400000 in
lemma sPart_factorization (Z : ℝ) (n : ℕ) :
    (sPart Z n).factorization = n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z) := by
  rw [sPart_eq_prod]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
set_option maxHeartbeats 2400000 in
lemma sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
set_option maxHeartbeats 2400000 in
lemma sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (sPart_ne_zero Z n) hn.ne', sPart_factorization]
  intro p
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h]
  · rw [filt_neg Z _ p h]; exact Nat.zero_le _
set_option maxHeartbeats 2400000 in
theorem srprod (Z : ℝ) (n : ℕ) : sPart Z n * rPart Z n = n := by
  unfold rPart
  exact Nat.mul_div_cancel' (sPart_dvd Z n)
set_option maxHeartbeats 2400000 in
theorem roughr (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z (rPart Z n) = 1 := by
  unfold ArcsMS.RZ
  rw [if_pos]
  intro p hp
  by_contra hle
  push_neg at hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ rPart Z n := Nat.dvd_of_mem_primeFactors hp
  have hr0 : rPart Z n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hfac : (rPart Z n).factorization p = 0 := by
    unfold rPart
    rw [Nat.factorization_div (sPart_dvd Z n), sPart_factorization, Finsupp.coe_tsub, Pi.sub_apply,
      filt_pos Z _ p hle, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hpr hr0).mp hdvd
  omega
set_option maxHeartbeats 2400000 in
theorem smooths (Z : ℝ) (n p : ℕ) (hp : p ∈ (sPart Z n).primeFactors) : (p : ℝ) ≤ Z := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : (sPart Z n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpr (sPart_ne_zero Z n)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [sPart_factorization] at h0
  by_contra h
  exact h0 (filt_neg Z _ p h)
set_option maxHeartbeats 2400000 in
lemma sPart_split (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hB : ∀ p ∈ b.primeFactors, Z < (p : ℝ)) :
    sPart Z (a * b) = a := by
  apply Nat.eq_of_factorization_eq (sPart_ne_zero Z _) ha
  intro p
  rw [sPart_factorization, Nat.factorization_mul ha hb]
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h, Finsupp.add_apply]
    have : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact absurd (hB p hm) (not_lt.mpr h)
    omega
  · rw [filt_neg Z _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)
set_option maxHeartbeats 2400000 in
lemma smooth_of_fixed (Z : ℝ) (a : ℕ) (ha : sPart Z a = a) :
    ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  exact smooths Z a p (ha.symm ▸ hp)
set_option maxHeartbeats 2400000 in
lemma fixed_of_smooth (Z : ℝ) (a : ℕ) (ha : a ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) : sPart Z a = a := by
  simpa using sPart_split Z a 1 ha one_ne_zero hA (by simp)
set_option maxHeartbeats 2400000 in
lemma smooth_dvd_sPart (Z : ℝ) (a n : ℕ) (ha : a ≠ 0) (hn : n ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hd : a ∣ n) : a ∣ sPart Z n := by
  rw [← Nat.factorization_le_iff_dvd ha (sPart_ne_zero Z n), sPart_factorization]
  have hf := (Nat.factorization_le_iff_dvd ha hn).mpr hd
  intro p
  by_cases hp : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p hp]; exact hf p
  · rw [filt_neg Z _ p hp]
    have hz : a.factorization p = 0 := by
      by_contra h
      have hm : p ∈ a.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      exact hp (hA p hm)
    rw [hz]
set_option maxHeartbeats 2400000 in
lemma rough_pos (Z : ℝ) (n : ℕ) (hn : n ≠ 0) : 0 < rPart Z n := by
  have hh := srprod Z n
  have : rPart Z n ≠ 0 := by intro h; rw [h, mul_zero] at hh; exact hn hh.symm
  omega
set_option maxHeartbeats 2400000 in
lemma rough_of_RZ (Z : ℝ) (d : ℕ) (hd : ArcsMS.RZ Z d = 1) :
    ∀ p ∈ d.primeFactors, Z < (p : ℝ) := by
  unfold ArcsMS.RZ at hd
  split_ifs at hd with h
  · exact h
  · norm_num at hd
set_option maxHeartbeats 2400000 in
lemma split_parts (Z : ℝ) (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hD : ArcsMS.RZ Z d = 1) :
    sPart Z (a*d) = a ∧ rPart Z (a*d) = d := by
  have hs := sPart_split Z a d ha hd hA (rough_of_RZ Z d hD)
  exact ⟨hs, by simp [rPart, hs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]⟩
set_option maxHeartbeats 2400000 in
lemma s0_smooth (Z : ℝ) (q s0 : ℕ) (hq : 0 < q) (hqZ : (q : ℝ) < Z)
    (hs : ∀ p ∈ s0.primeFactors, p ∣ q) :
    ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpq := Nat.le_of_dvd hq (hs p hp)
  exact (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq).trans hqZ.le
set_option maxHeartbeats 2400000 in
lemma drop_coprime (q s0 m : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    (if s0 ∣ m ∧ Nat.Coprime (m/s0) q then z * χ (m/s0 : ℕ) else 0) =
      if s0 ∣ m then z * χ (m/s0 : ℕ) else 0 := by
  classical
  by_cases hd : s0 ∣ m
  · by_cases hc : Nat.Coprime (m/s0) q
    · simp [hd, hc]
    · have hz : χ (m/s0 : ℕ) = 0 := by
        apply MulChar.map_nonunit
        simpa only [ZMod.isUnit_iff_coprime] using hc
      simp [hd, hc, hz]
  · simp [hd]
set_option maxHeartbeats 2400000 in
lemma phase_mul (h d : ℕ) (w : ℝ) :
    ((h*d : ℕ) : ℂ) ^ ((w : ℂ)*I) =
      (h : ℂ)^((w : ℂ)*I) * (d : ℂ)^((w : ℂ)*I) := by
  simpa only [Nat.cast_mul] using Complex.natCast_mul_natCast_cpow h d ((w : ℂ)*I)
set_option maxHeartbeats 2400000 in
lemma phase_add (m : ℕ) (hm : 0 < m) (v t : ℝ) :
    (m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I) = (m : ℂ)^(((t+v : ℝ) : ℂ)*I) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hm.ne')]
  congr 1
  push_cast
  ring
set_option maxHeartbeats 2400000 in
lemma phase_norm (h : ℕ) (hh : 0 < h) (w : ℝ) : ‖(h : ℂ)^((w : ℂ)*I)‖ = 1 := by
  have he : (h : ℂ) = ((h : ℝ) : ℂ) := by simp
  rw [he, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hh)]
  simp
end MalWork773
end
section
namespace MalWork773
open ArcsAL Complex Finset
noncomputable def block (M1 M2 U : ℝ) (h : ℕ) : Finset ℕ :=
  Icc (⌊max (M1 / (h : ℝ)) U⌋₊ + 1) ⌊M2 / (h : ℝ)⌋₊
noncomputable def smoothIndices (Z : ℝ) (J s0 : ℕ) : Finset ℕ :=
  (Icc 1 J).filter (fun s => sPart Z (s0*s) = s0*s)
noncomputable def sourceTerm (Z U M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ) (m : ℕ) : ℂ :=
  if s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) then
    g (sPart Z m) * ((ArithmeticFunction.moebius (rPart Z m) : ℤ) : ℂ) *
      χ (m/s0 : ℕ) * (m : ℂ)^((w : ℂ)*I)
  else 0
noncomputable def innerTerm (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ)^((w : ℂ)*I)
noncomputable def outerTerm (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (s : ℕ) : ℂ :=
  g (s0*s) * χ s * ((s0*s : ℕ) : ℂ)^((w : ℂ)*I)
set_option maxHeartbeats 2400000 in
lemma source_nonzero (Z U M1 M2 : ℝ) (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (m : ℕ) (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
  unfold sourceTerm at hne
  split_ifs at hne with h
  · exact h
  · exact (hne rfl).elim
set_option maxHeartbeats 2400000 in
lemma block_pos (M1 M2 U : ℝ) (h d : ℕ) (hd : d ∈ block M1 M2 U h) : 0 < d := by
  have := (mem_Icc.mp hd).1
  omega
set_option maxHeartbeats 2400000 in
lemma mem_block (M1 M2 U : ℝ) (h d : ℕ) (hh : 0 < h) (hU : 0 ≤ U) :
    d ∈ block M1 M2 U h ↔ M1 < (h : ℝ)*(d : ℝ) ∧
      (h : ℝ)*(d : ℝ) ≤ M2 ∧ U < (d : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha : 0 ≤ max (M1/(h : ℝ)) U := hU.trans (le_max_right _ _)
  constructor
  · intro hd
    have hdp := block_pos M1 M2 U h d hd
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hd
    have hleft : max (M1/(h : ℝ)) U < (d : ℝ) :=
      (Nat.floor_lt ha).mp (by omega)
    have hright : (d : ℝ) ≤ M2/(h : ℝ) := (Nat.le_floor_iff' hdp.ne').mp hhi
    exact ⟨(div_lt_iff₀ hh').mp (lt_of_le_of_lt (le_max_left _ _) hleft) |>.trans_eq (mul_comm _ _),
      by nlinarith [(le_div_iff₀ hh').mp hright], lt_of_le_of_lt (le_max_right _ _) hleft⟩
  · rintro ⟨hleft, hright, hdu⟩
    have hdpos : 0 < d := by exact_mod_cast (lt_of_le_of_lt hU hdu)
    apply mem_Icc.mpr
    constructor
    · have hmax : max (M1/(h : ℝ)) U < (d : ℝ) :=
        max_lt ((div_lt_iff₀ hh').mpr (by nlinarith)) hdu
      have := (Nat.floor_lt ha).mpr hmax
      omega
    · exact (Nat.le_floor_iff' hdpos.ne').mpr ((le_div_iff₀ hh').mpr (by nlinarith))
set_option maxHeartbeats 2400000 in
lemma source_at_product (Z U M1 M2 : ℝ) (s0 s d q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hs : 0 < s) (hd : 0 < d)
    (hsm : sPart Z (s0*s) = s0*s) (hr : ArcsMS.RZ Z d = 1)
    (hI : M1 < ((s0*s*d : ℕ) : ℝ) ∧ ((s0*s*d : ℕ) : ℝ) ≤ M2 ∧ U < (d : ℝ)) :
    sourceTerm Z U M1 M2 s0 q χ g w (s0*s*d) =
      outerTerm s0 q χ g w s * innerTerm Z w q χ d := by
  have hp := split_parts Z (s0*s) d (Nat.mul_pos hs0 hs).ne' hd.ne'
    (smooth_of_fixed Z _ hsm) hr
  have hdiv : s0 ∣ s0*s*d := by exact ⟨s*d, by ring⟩
  have he : (s0*s*d)/s0 = s*d := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs0]
  unfold sourceTerm outerTerm innerTerm
  rw [hp.1, hp.2, if_pos ⟨hdiv, hI.1, hI.2.1, hI.2.2⟩, he]
  have hc : χ (s*d : ℕ) = χ s * χ d := by rw [Nat.cast_mul, map_mul]
  rw [hc, phase_mul, hr, Complex.ofReal_one]
  ring
set_option maxHeartbeats 2400000 in
lemma source_eq_product (Z U M1 M2 : ℝ) (s0 q m : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z)
    (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    sourceTerm Z U M1 M2 s0 q χ g w m =
      outerTerm s0 q χ g w (sPart Z m/s0) * innerTerm Z w q χ (rPart Z m) := by
  have hc := source_nonzero Z U M1 M2 s0 q χ g w m hne
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hc.1
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  have hem : s0*(sPart Z m/s0)*rPart Z m = m := by rw [he, srprod]
  have hs : 0 < sPart Z m/s0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0
  have hfixed : sPart Z (s0*(sPart Z m/s0)) = s0*(sPart Z m/s0) := by
    rw [he]; exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
  have hI : M1 < ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ∧
      ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
    rw [hem]; exact hc.2
  have h := source_at_product Z U M1 M2 s0 (sPart Z m/s0) (rPart Z m) q χ g w hs0 hs
    (rough_pos Z m hm.ne') hfixed (roughr Z m) hI
  rwa [hem] at h
end MalWork773
end
section
namespace MalWork773
open ArcsAL Complex Finset
set_option maxHeartbeats 2400000 in
lemma reconstruct (Z : ℝ) (s0 m : ℕ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) (hd : s0 ∣ m) :
    s0*(sPart Z m/s0) = sPart Z m ∧ 0 < sPart Z m/s0 ∧
      s0*(sPart Z m/s0)*rPart Z m = m := by
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hd
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  exact ⟨he, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0,
    by rw [he, srprod]⟩
set_option maxHeartbeats 2400000 in
lemma inner_nonzero_rough (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ)
    (hne : innerTerm Z w q χ d ≠ 0) : ArcsMS.RZ Z d = 1 := by
  have hr : (ArcsMS.RZ Z d : ℂ) ≠ 0 := by
    intro h
    apply hne
    simp [innerTerm, h]
  unfold ArcsMS.RZ at hr ⊢
  by_cases h : ∀ p ∈ d.primeFactors, Z < (p : ℝ)
  · rw [if_pos h]
  · rw [if_neg h] at hr
    exact (hr (by rfl)).elim
set_option maxHeartbeats 2400000 in
lemma reindex_source (Z U M M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hM : 0 < M) (hM2 : M2 ≤ 2*M) (hU : 0 ≤ U) (hs0 : 0 < s0)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) :
    ∑ m ∈ Icc 1 ⌊2*M⌋₊, sourceTerm Z U M1 M2 s0 q χ g w m =
      ∑ s ∈ smoothIndices Z ⌊2*M⌋₊ s0, outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 U (s0*s), innerTerm Z w q χ d := by
  classical
  let J : ℕ := ⌊2*M⌋₊
  let S := smoothIndices Z J s0
  let T := S.sigma (fun s => block M1 M2 U (s0*s))
  have hfwd (m : ℕ) (hm : m ∈ Icc 1 J)
      (hn : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
      (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ T := by
    have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
    have hmpos : 0 < m := (mem_Icc.mp hm).1
    obtain ⟨he, hsp, hem⟩ := reconstruct Z s0 m hs0 hmpos hS hc.1
    have hsle : sPart Z m/s0 ≤ J :=
      (Nat.div_le_self _ _).trans ((Nat.le_of_dvd hmpos (sPart_dvd Z m)).trans (mem_Icc.mp hm).2)
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hsp, hsle⟩, ?_⟩
      rw [he]
      exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
    · apply (mem_block M1 M2 U (s0*(sPart Z m/s0)) (rPart Z m)
        (Nat.mul_pos hs0 hsp) hU).mpr
      have hr : (s0 : ℝ)*((sPart Z m/s0 : ℕ) : ℝ)*(rPart Z m : ℝ) = (m : ℝ) := by exact_mod_cast hem
      simpa only [Nat.cast_mul, ← mul_assoc, hr] using hc.2
  trans ∑ p ∈ T, outerTerm s0 q χ g w p.1 * innerTerm Z w q χ p.2
  · apply sum_bij_ne_zero
      (fun m _ _ => (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)))
    · exact hfwd
    · intro m hm hn n hnm hnn heq
      have hmpos : 0 < m := (mem_Icc.mp hm).1
      have hnpos : 0 < n := (mem_Icc.mp hnm).1
      have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
      have hcn := source_nonzero Z U M1 M2 s0 q χ g w n hnn
      have hmrec := (reconstruct Z s0 m hs0 hmpos hS hc.1).2.2
      have hnrec := (reconstruct Z s0 n hs0 hnpos hS hcn.1).2.2
      have he1 : sPart Z m/s0 = sPart Z n/s0 := congrArg Sigma.fst heq
      have he2 : rPart Z m = rPart Z n := congrArg Sigma.snd heq
      rw [he1, he2, hnrec] at hmrec
      exact hmrec.symm
    · intro p hp hn
      obtain ⟨hsS, hdI⟩ := mem_sigma.mp hp
      obtain ⟨hsI, hsmooth⟩ := mem_filter.mp hsS
      have hspos : 0 < p.1 := (mem_Icc.mp hsI).1
      have hdpos := block_pos M1 M2 U (s0*p.1) p.2 hdI
      have hr := inner_nonzero_rough Z w q χ p.2 (right_ne_zero_of_mul hn)
      have hhpos := Nat.mul_pos hs0 hspos
      have hparts := split_parts Z (s0*p.1) p.2 hhpos.ne' hdpos.ne'
        (smooth_of_fixed Z _ hsmooth) hr
      have hb := (mem_block M1 M2 U (s0*p.1) p.2 hhpos hU).mp hdI
      have hmr : ((s0*p.1*p.2 : ℕ) : ℝ) ≤ 2*M := by
        simpa only [Nat.cast_mul] using hb.2.1.trans hM2
      have hmpos : 0 < s0*p.1*p.2 := Nat.mul_pos hhpos hdpos
      have hmI : s0*p.1*p.2 ∈ Icc 1 J :=
        mem_Icc.mpr ⟨hmpos, (Nat.le_floor_iff' hmpos.ne').mpr hmr⟩
      have hI : M1 < ((s0*p.1*p.2 : ℕ) : ℝ) ∧ ((s0*p.1*p.2 : ℕ) : ℝ) ≤ M2 ∧ U < (p.2 : ℝ) := by
        simpa only [Nat.cast_mul] using hb
      have heq := source_at_product Z U M1 M2 s0 p.1 p.2 q χ g w hs0 hspos hdpos hsmooth hr hI
      refine ⟨s0*p.1*p.2, hmI, heq.symm ▸ hn, ?_⟩
      apply Sigma.ext
      · rw [hparts.1, Nat.mul_div_cancel_left _ hs0]
      · simpa only [heq_iff_eq] using hparts.2
    · intro m hm hn
      exact source_eq_product Z U M1 M2 s0 q m χ g w hs0 (mem_Icc.mp hm).1 hS hn
  · change (∑ p ∈ S.sigma _, _) = _
    rw [← sum_sigma' S (fun s => block M1 M2 U (s0*s))
      (fun s d => outerTerm s0 q χ g w s * innerTerm Z w q χ d)]
    apply sum_congr rfl
    intro s hs
    exact (mul_sum _ _ _).symm
set_option maxHeartbeats 2400000 in
lemma mal_source (x κ M t : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ)
    (v M1 M2 : ℝ) (g : ℕ → ℂ) (hM : 0 < M) (hM1 : M ≤ M1)
    (hα : ∀ m : ℤ, α m = if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
      (m : ℂ)^((v : ℂ)*I) * g (sPart (Real.exp (Real.log x^(1-κ))) m.toNat) *
        ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m.toNat) : ℤ) : ℂ) *
        (if x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m.toNat : ℝ) then 1 else 0)
      else 0) :
    Mal M q s0 χ α t = (M : ℂ)⁻¹ *
      ∑ m ∈ Icc 1 ⌊2*M⌋₊,
        sourceTerm (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M1 M2 s0 q χ g (t+v) m := by
  classical
  unfold Mal ArcsMV.dpoly
  congr 1
  apply sum_congr rfl
  intro m hm
  dsimp only
  rw [drop_coprime]
  rw [hα (m : ℤ)]
  simp only [Int.cast_natCast, Int.toNat_natCast, sourceTerm]
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  by_cases hd : s0 ∣ m
  · by_cases hI : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · by_cases hU : x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)
      · rw [if_pos hd, if_pos hI, if_pos hU, if_pos ⟨hd, hI.1, hI.2, hU⟩]
        simp only [mul_one]
        have hp := phase_add m hmpos v t
        calc
          _ = (g (sPart (Real.exp (Real.log x^(1-κ))) m) *
            ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m) : ℤ) : ℂ) * χ (m/s0 : ℕ)) *
            ((m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I)) := by ring
          _ = _ := by rw [hp]
      · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
        rw [if_pos hd, if_pos hI, if_neg hU, if_neg hn]
        simp only [mul_zero, zero_mul]
    · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
      rw [if_pos hd, if_neg hI, if_neg hn]
      simp only [zero_mul]
  · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
    rw [if_neg hd, if_neg hn]
    simp only [zero_mul]
end MalWork773
end
section
namespace MalWork773
open Filter Asymptotics
set_option maxHeartbeats 2400000 in
lemma eventually_ranges (B κ : ℝ) (hB : 0 < B) (hκ : κ < 1) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 1 + Real.log 4 ≤ Real.log x ∧
      Real.log x ^ B < Real.exp (Real.log x ^ (1-κ)) ∧
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
  have hc : 0 < 1-κ := by linarith
  have ho := (isLittleO_log_rpow_atTop hc).const_mul_left B
  have he := ho.def (by norm_num : 0 < (1/2 : ℝ))
  have hl : ∀ᶠ L : ℝ in atTop, L ^ B < Real.exp (L ^ (1-κ)) := by
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with L hh hL
    have hLpos : 0 < L := by linarith
    have hpow : 0 < L ^ (1-κ) := Real.rpow_pos_of_pos hLpos _
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB.le hlog),
      abs_of_pos hpow] at hh
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hu : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/30 : ℝ))).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hh hx
    calc
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/30 : ℝ) * x ^ (1/6 : ℝ) :=
        mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx.le _)
      _ = x ^ (1/5 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  filter_upwards [Real.tendsto_log_atTop.eventually hl, hu,
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 + Real.log 4))]
    with x hx1 hx2 hx3 hx4
  exact ⟨hx3, hx4, hx1, hx2⟩
set_option maxHeartbeats 2400000 in
lemma frequency_bound (x t v : ℝ) (hx : 2 ≤ x) (ht : |t| ≤ x ^ (2 : ℝ))
    (hv : |v| ≤ x) : |t+v| ≤ x ^ (3 : ℝ) := by
  norm_num only [Real.rpow_ofNat] at ht ⊢
  have h0 : 0 ≤ x := by linarith
  have hsq : x ≤ x^2 := by nlinarith
  have hcub : x^2+x ≤ x^3 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ x^2) (by linarith : 0 ≤ x-2)]
  exact (abs_add_le t v).trans ((add_le_add ht hv).trans hcub)
set_option maxHeartbeats 2400000 in
lemma harmonic_full (x M : ℝ) (hx : 0 < x) (hlog : 1 + Real.log 4 ≤ Real.log x)
    (hM : 0 < M) (hMx : M ≤ 2*x) :
    ∑ j ∈ Finset.Icc 1 ⌊2*M⌋₊, (1/(j : ℝ)) ≤ 2 * Real.log x := by
  let J : ℕ := ⌊2*M⌋₊
  have hJ : (J : ℝ) ≤ 4*x := (Nat.floor_le (by positivity : 0 ≤ 2*M)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hz : J = 0
  · change (∑ j ∈ Finset.Icc 1 J, 1/(j : ℝ)) ≤ _
    simp only [hz, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), Finset.sum_empty]
    linarith
  · have hJp : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    calc
      _ = (harmonic J : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, J]
      _ ≤ 1 + Real.log J := harmonic_le_one_add_log J
      _ ≤ 1 + Real.log (4*x) := add_le_add_right (Real.log_le_log hJp hJ) 1
      _ = 1 + (Real.log 4 + Real.log x) := by rw [Real.log_mul (by norm_num) hx.ne']
      _ ≤ 2 * Real.log x := by linarith
end MalWork773
end
section
namespace MalWork773
open ArcsAL Complex Finset
set_option maxHeartbeats 2400000 in
lemma block_bound (x κ M M1 M2 w A Km : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hM1 : M ≤ M1) (hM2 : M2 ≤ 2*M) (hx : 1 ≤ x)
    (hU : 2*x^(1/6 : ℝ) ≤ x^(1/5 : ℝ))
    (hMel : ∀ D : ℝ, x^(1/6 : ℝ) ≤ D → D ≤ 2*x → ∀ a b : ℝ,
      D ≤ a → b ≤ 2*D →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          Km * D * Real.log x^(-A)) :
    ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A) := by
  intro h hh
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hD : 0 < M/(h : ℝ) := div_pos hM hp
  have hDupper : M/(h : ℝ) ≤ 2*x := (div_le_self hM.le h1).trans hMx
  have hU0 : 0 ≤ x^(1/5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  let a0 : ℝ := max (M1/(h : ℝ)) (x^(1/5 : ℝ))
  let a : ℝ := (⌊a0⌋₊ + 1 : ℕ)
  let b : ℝ := M2/(h : ℝ)
  have ha0 : 0 ≤ a0 := hU0.trans (le_max_right _ _)
  have halt : a0 < a := by simpa only [a, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a0
  have hDa : M/(h : ℝ) ≤ a :=
    (div_le_div_of_nonneg_right hM1 hp.le).trans ((le_max_left _ _).trans halt.le)
  have hb : b ≤ 2*(M/(h : ℝ)) := by
    dsimp [b]
    calc M2/(h : ℝ) ≤ (2*M)/(h : ℝ) := div_le_div_of_nonneg_right hM2 hp.le
         _ = _ := by ring
  have ha : ⌈a⌉₊ = ⌊a0⌋₊+1 := Nat.ceil_natCast _
  by_cases hne : (block M1 M2 (x^(1/5 : ℝ)) h).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hi := (mem_block M1 M2 (x^(1/5 : ℝ)) h d hh hU0).mp hd
    have hd2 : (d : ℝ) ≤ 2*(M/(h : ℝ)) := by
      calc (d : ℝ) ≤ M2/(h : ℝ) := (le_div_iff₀ hp).mpr (by nlinarith [hi.2.1])
           _ ≤ _ := hb
    have hDlower : x^(1/6 : ℝ) ≤ M/(h : ℝ) := by linarith [hi.2.2]
    have hm := hMel (M/(h : ℝ)) hDlower hDupper a b hDa hb
    have he : Icc ⌈a⌉₊ ⌊b⌋₊ = block M1 M2 (x^(1/5 : ℝ)) h := by rw [ha]; rfl
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Km 0) hD.le) (Real.rpow_nonneg hlog0 _))
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right Km 0) hD.le) (Real.rpow_nonneg hlog0 _)
set_option maxHeartbeats 2400000 in
lemma outer_norm (s0 q : ℕ) (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hg : ∀ n, ‖g n‖ ≤ 1) : ∀ s : ℕ, 0 < s →
      ‖outerTerm s0 q χ g w s‖ ≤ 1 := by
  intro s hs
  unfold outerTerm
  rw [norm_mul, norm_mul, phase_norm _ (Nat.mul_pos hs0 hs), mul_one]
  simpa using mul_le_mul (hg _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one
set_option maxHeartbeats 2400000 in
lemma assemble_bound (x κ M M1 M2 w A Km : ℝ) (q s0 : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hx : 0 < x) (hlog : 1+Real.log 4 ≤ Real.log x) (hs0 : 0 < s0)
    (hg : ∀ n, ‖g n‖ ≤ 1)
    (hb : ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A)) :
    ‖(M : ℂ)⁻¹ *
      ∑ s ∈ smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0,
        outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (2*max Km 0) * Real.log x^(1-A)/(s0 : ℝ) := by
  classical
  let S := smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0
  have hs0r : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hlog0 : 0 < Real.log x := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hkn : 0 ≤ max Km 0 := le_max_right _ _
  have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0.le _
  have hsum : ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
          innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) *
        ∑ s ∈ S, (1/(s : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hsp : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hsr : (0 : ℝ) < s := by exact_mod_cast hsp
    rw [norm_mul]
    calc
      _ ≤ 1 * (max Km 0 * (M/((s0*s : ℕ) : ℝ)) * Real.log x^(-A)) :=
        mul_le_mul (outer_norm s0 q χ g w hs0 hg s hsp) (hb (s0*s) (Nat.mul_pos hs0 hsp))
          (norm_nonneg _) zero_le_one
      _ = _ := by push_cast; field_simp <;> ring
  have hH : ∑ s ∈ S, (1/(s : ℝ)) ≤ 2*Real.log x := by
    calc
      _ ≤ ∑ s ∈ Icc 1 ⌊2*M⌋₊, (1/(s : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro s _ _; positivity
      _ ≤ _ := harmonic_full x M hx hlog hM hMx
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  calc
    _ ≤ M⁻¹ * ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ((max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) * (2*Real.log x)) :=
      mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hH (by positivity))) (by positivity)
    _ = _ := by
      have he : Real.log x^(-A) * Real.log x = Real.log x^(1-A) := by
        calc
          _ = Real.log x^(-A) * Real.log x^(1 : ℝ) := by rw [Real.rpow_one]
          _ = Real.log x^(-A+1) := (Real.rpow_add hlog0 (-A) 1).symm
          _ = _ := by congr 1; ring
      calc
        _ = (2*max Km 0) * (Real.log x^(-A) * Real.log x)/(s0 : ℝ) := by field_simp <;> ring
        _ = _ := by rw [he]
end MalWork773
end
section
namespace MalWork773
open ArcsAL Complex Finset
set_option maxHeartbeats 2400000 in
theorem malPoint : ArcsALPlan.MalPoint := by
  intro hMellin B A κ hB hA hκ hκ1
  obtain ⟨Km, xm, hm⟩ := hMellin (1/6) B 3 κ A (by norm_num) hB (by norm_num) hκ hκ1 hA
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_ranges B κ hB hκ1)
  refine ⟨2*max Km 0, max 1 (max xm xr), by positivity, le_max_left _ _, ?_⟩
  intro x hx M t q s0 χ α hM hMx hq hqb hs0 hs0p hAdm ht
  have hxm : xm ≤ x := (le_max_left xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  have hxxr : xr ≤ x := (le_max_right xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  obtain ⟨hx2, hlog, hqZ, hU⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hs0pos : 0 < s0 := hs0
  have hS := s0_smooth (Real.exp (Real.log x^(1-κ))) q s0 hq (hqb.trans_lt hqZ) hs0p
  obtain ⟨v, M1, M2, g, hv, hM1, h12, hM2, hg, hα⟩ := hAdm
  have hf := frequency_bound x t v hx2 ht hv
  have hb := block_bound x κ M M1 M2 (t+v) A Km q χ hM hMx hM1 hM2 (by linarith) hU
    (fun D hD hD2 a b ha hb => by
      exact hm x hxm D hD hD2 a b ha hb q χ hq hqb (t+v) hf)
  rw [mal_source x κ M t q s0 χ α v M1 M2 g hM hM1 hα,
    reindex_source (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M M1 M2 s0 q χ g (t+v)
      hM hM2 (Real.rpow_nonneg hxpos.le _) hs0pos hS]
  exact assemble_bound x κ M M1 M2 (t+v) A Km q s0 χ g hM hMx hxpos hlog hs0pos hg hb
end MalWork773
end
section
open Finset ArcsMV ArcsAL ArcsALPlan
namespace MvMajProof772
set_option maxHeartbeats 2400000 in
theorem sum_dvd_reindex (s0 : ℕ) (g : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Icc 1 J, (if s0 ∣ n then g (n / s0) else 0) =
      ∑ j ∈ Icc 1 (J / s0), g j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ J + 1 by omega), ih, Nat.succ_div]
    by_cases h : s0 ∣ J + 1
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (J / s0))]
    · simp only [h, ↓reduceIte, add_zero]
set_option maxHeartbeats 2400000 in
theorem sum_sq_le (J s0 : ℕ) (a : ℕ → ℂ) (B : ℝ)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤
      B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
  calc ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 J,
          (if s0 ∣ n then (B * (((n / s0).divisors.card : ℕ) : ℝ)) ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro n _
        have h1 := h n
        by_cases hn : s0 ∣ n
        · simp only [hn, ↓reduceIte] at h1 ⊢
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · simp only [hn, ↓reduceIte] at h1 ⊢
          have h2 : ‖a n‖ = 0 := le_antisymm h1 (norm_nonneg _)
          rw [h2]
          norm_num
    _ = ∑ j ∈ Icc 1 (J / s0), (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2 :=
        sum_dvd_reindex s0 (fun j => (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2) J
    _ = B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
set_option maxHeartbeats 2400000 in
theorem core (hT2 : Tau2) (hMV : MV) (x cX P T0 T B : ℝ) (s0 J : ℕ) (a : ℕ → ℂ)
    (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hP : 0 < P) (hPx : P ≤ cX * x) (hJ : (J : ℝ) ≤ 4 * P) (hs0 : 1 ≤ s0)
    (hT : 0 ≤ T)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2) ≤
      1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
  have hxpos : 0 < x := by
    have : 0 < 4 * Real.exp 1 * cX := by positivity
    linarith
  have hmv := hMV J a T0 T hT
  have hS := sum_sq_le J s0 a B h
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hRHS0 : 0 ≤ 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
    positivity
  rcases Nat.eq_zero_or_pos (J / s0) with hk | hk
  ·
    rw [hk] at hS
    have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := rfl
    rw [hI, Finset.sum_empty, mul_zero] at hS
    have hS' : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 = 0 := le_antisymm hS hS0
    rw [hS', mul_zero] at hmv
    linarith
  ·
    have hsJ : s0 ≤ J := by
      have h1 := (Nat.le_div_iff_mul_le (show 0 < s0 by omega)).1 hk
      omega
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (le_trans hs0 hsJ)
    have hk1 : (1 : ℝ) ≤ ((J / s0 : ℕ) : ℝ) := by exact_mod_cast hk
    have htau := hT2 ((J / s0 : ℕ) : ℝ) hk1
    rw [Nat.floor_natCast] at htau
    have hkJ : ((J / s0 : ℕ) : ℝ) ≤ (J : ℝ) / s0 := Nat.cast_div_le
    have hk4 : ((J / s0 : ℕ) : ℝ) ≤ 4 * P / s0 :=
      le_trans hkJ (div_le_div_of_nonneg_right hJ hs0pos.le)
    have hJx : (J : ℝ) ≤ x * (x / Real.exp 1) := by
      have h1 : 4 * cX ≤ x / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        linarith
      calc (J : ℝ) ≤ 4 * P := hJ
        _ ≤ 4 * (cX * x) := by linarith
        _ = x * (4 * cX) := by ring
        _ ≤ x * (x / Real.exp 1) := by gcongr
    have hlogJ : Real.log (J : ℝ) ≤ 2 * Real.log x - 1 := by
      have h1 := Real.log_le_log (by linarith) hJx
      rw [Real.log_mul hxpos.ne' (by positivity),
        Real.log_div hxpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hlogk : Real.log ((J / s0 : ℕ) : ℝ) ≤ Real.log (J : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self J s0)
    have hlogk0 : 0 ≤ Real.log ((J / s0 : ℕ) : ℝ) := Real.log_nonneg hk1
    have hlogJ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ1
    have hsum : ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 ≤
        4 * P / s0 * (2 * Real.log x) ^ 3 := by
      calc _ ≤ ((J / s0 : ℕ) : ℝ) * (1 + Real.log ((J / s0 : ℕ) : ℝ)) ^ 3 := htau
        _ ≤ 4 * P / s0 * (2 * Real.log x) ^ 3 := by
          gcongr
          linarith
    have hA : T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ T + 32 * P * Real.log x := by
      have h1 : 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ 4 * (4 * P) * (2 * Real.log x) := by
        gcongr
        linarith
      linarith
    have hA0 : 0 ≤ T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) := by positivity
    have hS2 : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤ B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3) :=
      le_trans hS (mul_le_mul_of_nonneg_left hsum (sq_nonneg B))
    have hL0 : 0 ≤ Real.log x := by linarith
    calc (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2)
        ≤ (T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ))) * ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := hmv
      _ ≤ (T + 32 * P * Real.log x) * (B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3)) :=
          mul_le_mul hA hS2 hS0 (le_trans hA0 hA)
      _ = 32 * B ^ 2 * Real.log x ^ 3 * P * (T + 32 * P * Real.log x) / s0 := by ring
      _ ≤ 32 * B ^ 2 * Real.log x ^ 3 * P * (32 * Real.log x * (P + T)) / s0 := by
          gcongr
          nlinarith
      _ = 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
          field_simp
          ring
set_option maxHeartbeats 2400000 in
theorem rpow_split (L C : ℝ) (hL : 0 < L) :
    L ^ (2 * C + 4) = (L ^ C) ^ 2 * L ^ 4 := by
  rw [Real.rpow_add hL, mul_comm 2 C, Real.rpow_mul hL.le]
  norm_num
set_option maxHeartbeats 2400000 in
theorem bound_of_coef (hT2 : Tau2) (hMV : MV) (C x cX M N T0 T : ℝ) (s0 : ℕ) (a : ℕ → ℂ)
    (F : ℝ → ℂ) (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hM : 0 < M) (hN : 0 < N) (hMN : M * N ≤ cX * x) (hs0 : 1 ≤ s0) (hT : 0 ≤ T)
    (hid : ∀ t : ℝ, F t = dpoly ⌊4 * (M * N)⌋₊ a t)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) else 0) :
    (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) ≤
      1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
  have hP : 0 < M * N := mul_pos hM hN
  have hJ : ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 4 * (M * N) := Nat.floor_le (by positivity)
  have hbd' : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) else 0 := by
    intro n
    have h1 := hbd n
    by_cases hn : s0 ∣ n
    · simp only [hn, ↓reduceIte] at h1 ⊢
      calc ‖a n‖ ≤ Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) := h1
        _ = Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) := by ring
    · simp only [hn, ↓reduceIte] at h1 ⊢
      exact h1
  have hint : (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) =
      ∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2 := by
    simp only [hid]
  rw [hint]
  have hcore := core hT2 hMV x cX (M * N) T0 T (Real.log x ^ C / (M * N)) s0
    ⌊4 * (M * N)⌋₊ a hcX hx hL hP hMN hJ hs0 hT hbd'
  have hLpos : 0 < Real.log x := by linarith
  calc (∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2)
      ≤ 1024 * (Real.log x ^ C / (M * N)) ^ 2 * (M * N) ^ 2 * Real.log x ^ 4 / (s0 : ℝ) *
          (1 + T / (M * N)) := hcore
    _ = 1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
        rw [rpow_split (Real.log x) C hLpos]
        field_simp
set_option maxHeartbeats 2400000 in
theorem main : MvMajFromCoef := by
  intro hCB hT2 hMV C cX hC hcX
  refine ⟨1024, max (Real.exp 1) (4 * Real.exp 1 * cX), ?_⟩
  intro x hx M N T0 T q s0 χm χk α β hs0 hM hN hMN hT hαs hαb hβs hβb
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxc : 4 * Real.exp 1 * cX ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxe
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  obtain ⟨hid, hbd⟩ := hCB C x M N hC hL1 hMpos hNpos q s0 χm χk α β hs0 hαs hαb hβs hβb
  exact bound_of_coef hT2 hMV C x cX M N T0 T s0 _
    (fun t => Mal M q s0 χm α t * Nbe N q χk β t) hcX hxc hL1 hMpos hNpos hMN hs0 hT hid hbd
end MvMajProof772
end
section
namespace MvMajRoot772
set_option maxHeartbeats 2400000 in
theorem root (h15 : ArcsALPlan.CoefBound) (h16 : ArcsALPlan.Tau2)
    (h17 : ArcsALPlan.MvMajFromCoef) : ArcsAL.MvMaj :=
  fun hMV => h17 h15 h16 hMV
end MvMajRoot772
end
section
namespace Audit770Root
set_option maxHeartbeats 2400000 in
theorem arcL2_of_parts (h9 : ArcsAL.MvMaj) (h18 : ArcsALPlan.AdmBounds) (h19 : ArcsALPlan.MalPoint)
    (h20 : ArcsALPlan.SmallPart) (h22 : ArcsALPlan.SparsePart) (h23 : ArcsALPlan.BandSplit)
    (h24 : ArcsALPlan.ArcL2FromParts) : ArcsAL.ArcL2 :=
  fun hZ hS2 hMel hMV => h24 h18 (h20 (h9 hMV)) (h22 hS2 (h19 hMel)) h23 hZ
end Audit770Root
end
section
open ArcsMV ArcsAL MeasureTheory
namespace ArcsALSmall774
set_option maxHeartbeats 2400000 in
lemma dpolyContinuous774 (N : ℕ) (a : ℕ → ℂ) : Continuous (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  refine continuous_finset_sum _ (fun n hn => ?_)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact continuous_const.mul
    (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const) (Or.inl hn0))
set_option maxHeartbeats 2400000 in
theorem smallPart774 : ArcsALPlan.SmallPart := by
  intro hMV As Bt C cX hAs hBt hC hcX
  obtain ⟨K, x0, hK⟩ := hMV C cX hC hcX
  refine ⟨3 * max K 0, max x0 (Real.exp 1), by positivity, ?_, ?_⟩
  · exact le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
  intro x hx M N P u q s0 χm χk Pset w α β hs0 hM hN hMN hαs hαn hβs hβn
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxe
  have hLpos : 0 < Real.log x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hs0pos : (0:ℝ) < s0 := by exact_mod_cast hs0
  set L := Real.log x with hLdef
  have hLBt : 1 ≤ L ^ Bt := Real.one_le_rpow hL hBt.le
  set H := M * N * L ^ Bt with hHdef
  have hHpos : 0 < H := by positivity
  have hmv := hK x hx0 M N (-H) (2 * H) q s0 χm χk α β hs0 hM hN hMN (by linarith)
    hαs hαn hβs hβn
  rw [show -H + 2 * H = H by ring] at hmv
  have hcontMal : Continuous (fun t => Mal M q s0 χm α t) := by
    unfold Mal; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontNbe : Continuous (fun t => Nbe N q χk β t) := by
    unfold Nbe; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontG : Continuous
      (fun t => (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hcontMal.mul hcontNbe).norm.pow 2)
  have hle : (∫ t in (-H)..H, if ‖Ps P Pset w (t + u)‖ ≤ L ^ (-As) then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)
      ≤ ∫ t in (-H)..H, (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only [Pi.zero_apply]
        split_ifs <;> positivity)
    · exact (hcontG.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        split_ifs with h
        · rw [norm_mul, mul_pow]
          have h1 : ‖Ps P Pset w (t + u)‖ ^ 2 ≤ (L ^ (-As)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          calc ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
              = ‖Ps P Pset w (t + u)‖ ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by
                ring
            _ ≤ (L ^ (-As)) ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by gcongr
        · positivity)
  rw [intervalIntegral.integral_const_mul] at hle
  have hfac : (L ^ (-As)) ^ 2 = L ^ (-2 * As) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have h1T : 2 * H / (M * N) = 2 * L ^ Bt := by
    rw [hHdef]; field_simp
  have key : K * (1 + 2 * L ^ Bt) ≤ 3 * max K 0 * L ^ Bt := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K 0)
      (by positivity : (0:ℝ) ≤ 1 + 2 * L ^ Bt)
    nlinarith [le_max_right K 0, hLBt]
  have hsplit : L ^ (-2 * As + 2 * C + 4 + Bt) = L ^ (-2 * As) * L ^ (2 * C + 4) * L ^ Bt := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
  have hP : 0 ≤ L ^ (-2 * As) * L ^ (2 * C + 4) / s0 := by positivity
  calc _ ≤ _ := hle
    _ ≤ (L ^ (-As)) ^ 2 * (K * L ^ (2 * C + 4) / s0 * (1 + 2 * H / (M * N))) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (K * (1 + 2 * L ^ Bt)) := by
        rw [hfac, h1T]; ring
    _ ≤ (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (3 * max K 0 * L ^ Bt) :=
        mul_le_mul_of_nonneg_left key hP
    _ = 3 * max K 0 * L ^ (-2 * As + 2 * C + 4 + Bt) / s0 := by
        rw [hsplit]; ring
end ArcsALSmall774
end
section
namespace SparseWork775
open ArcsMV ArcsAL MeasureTheory Set Filter Asymptotics
set_option maxHeartbeats 2400000 in
lemma eventually_sizes (B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      c * Real.log x ^ B ≤ x ∧ c / 2 ≤ x ^ (1/6 : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop B (by norm_num : 0 < (1 : ℝ))).const_mul_left c
  have he := ho.def (by norm_num : 0 < (1 : ℝ))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/6 : ℝ))).eventually
    (eventually_ge_atTop (c/2))
  filter_upwards [he, ht, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hh hpow hx hL
  refine ⟨hx, hL, ?_, hpow⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _)),
    Real.rpow_one, abs_of_nonneg (by linarith : 0 ≤ x), one_mul] using hh
set_option maxHeartbeats 2400000 in
lemma dpoly_continuous (J : ℕ) (a : ℕ → ℂ) : Continuous (dpoly J a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  apply continuous_const.mul
  apply Continuous.const_cpow (by fun_prop)
  left
  exact_mod_cast hn0.ne'
set_option maxHeartbeats 2400000 in
lemma nbe_continuous (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) :
    Continuous (Nbe N q χ β) :=
  continuous_const.mul (dpoly_continuous _ _)
set_option maxHeartbeats 2400000 in
lemma ps_le_two (P : ℝ) (hP : 0 < P) (Pset : Finset ℕ) (w : ℕ → ℂ)
    (hPset : ∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P)
    (hw : ∀ p : ℕ, ‖w p‖ ≤ 1) (v : ℝ) : ‖Ps P Pset w v‖ ≤ 2 := by
  have hsub : Pset ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
    intro p hp
    obtain ⟨hpr, -, hlt⟩ := hPset p hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_lt.le, Nat.le_floor hlt.le⟩
  have hcard : (Pset.card : ℝ) ≤ 2 * P := by
    have h1 : Pset.card ≤ ⌊2 * P⌋₊ := by
      simpa using Finset.card_le_card hsub
    calc (Pset.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * P := Nat.floor_le (by positivity)
  have hsum : ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ Pset.card := by
    calc ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖
        ≤ ∑ p ∈ Pset, ‖w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : 0 < p := (hPset p hp).1.pos
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
          simpa using hw p
      _ = Pset.card := by simp
  unfold Ps
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
  calc P⁻¹ * ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ P⁻¹ * (2 * P) := by
        gcongr; exact hsum.trans hcard
    _ = 2 := by field_simp
set_option maxHeartbeats 2400000 in
lemma cell_maxima (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ τ : ℤ → ℝ, ∀ n : ℤ, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), g t ≤ g (τ n) := by
  have hh : ∀ n : ℤ, ∃ v : ℝ, (n : ℝ) ≤ v ∧ v ≤ (n : ℝ)+1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ)+1), g t ≤ g v := by
    intro n
    obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : (n : ℝ) ≤ (n : ℝ)+1)) hg.continuousOn
    exact ⟨v, hv.1, hv.2, hmax⟩
  choose τ hτ using hh
  exact ⟨τ, hτ⟩
set_option maxHeartbeats 2400000 in
lemma cell_integral_bound (R : ℝ) (S : Finset ℤ) (F : ℝ → ℝ) (a : ℤ → ℝ)
    (hR : 0 ≤ R) (hF : ∀ t, 0 ≤ F t) (ha : ∀ n ∈ S, 0 ≤ a n)
    (hcover : ∀ t ∈ Icc (-R) R, F t ≠ 0 →
      ∃ n ∈ S, t ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧ F t ≤ a n) :
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, a n := by
  classical
  let H : ℝ → ℝ := fun t => ∑ n ∈ S, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t
  have hci : ∀ n ∈ S, Integrable ((Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ : ℝ => a n)) := by
    intro n hn
    exact (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hH : Integrable H := integrable_finsetSum S hci
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    apply Finset.sum_nonneg
    intro n hn
    exact indicator_nonneg (fun _ _ => ha n hn) t
  have hle : ∀ t, (Ioc (-R) R).indicator F t ≤ H t := by
    intro t
    by_cases ht : t ∈ Ioc (-R) R
    · rw [indicator_of_mem ht]
      by_cases hz : F t = 0
      · rw [hz]; exact hH0 t
      · obtain ⟨n, hn, htn, hFn⟩ := hcover t ⟨ht.1.le, ht.2⟩ hz
        calc
          F t ≤ a n := hFn
          _ = (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t := (indicator_of_mem htn (fun _ : ℝ => a n)).symm
          _ ≤ H t := by
            apply Finset.single_le_sum (f := fun j : ℤ => (Icc (j : ℝ) ((j : ℝ)+1)).indicator (fun _ => a j) t) _ hn
            intro j hj
            exact indicator_nonneg (fun _ _ => ha j hj) t
    · rw [indicator_of_notMem ht]
      exact hH0 t
  have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => indicator_nonneg (fun t _ => hF t) t))
    hH (Filter.Eventually.of_forall hle)
  rw [integral_indicator measurableSet_Ioc] at hi
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  calc
    (∫ t in Ioc (-R) R, F t) ≤ ∫ t, H t := hi
    _ = ∑ n ∈ S, a n := by
      rw [show (∫ t, H t) = ∑ n ∈ S, ∫ t, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t from
        integral_finsetSum S hci]
      apply Finset.sum_congr rfl
      intro n hn
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [measureReal_def, Real.volume_Icc]
end SparseWork775
end
section
namespace SparseWork775
open ArcsMV ArcsAL ArcsALPlan MeasureTheory Set Filter
set_option maxHeartbeats 2400000 in
theorem sparsePart : ArcsALPlan.SparsePart := by
  classical
  intro hS2 hMP cz Cz x1 hcz hZ As A Bq Bt C κ ϑ cX
    hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hflat1 hflat2
  obtain ⟨KM, xM, hKM, hxM, hMP⟩ := hMP Bq A κ hBq hA hκ hκ1
  obtain ⟨KS, xS, hS⟩ := hS2 cz Cz x1 hcz hZ As Bt ϑ C Cflat cX
    hAs hBt hϑ hϑ1 hC hcX hflat1 hflat2
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_sizes Bt cX hcX)
  refine ⟨4 * KM^2 * max KS 0, max (max 1 xM) (max xS xr), by positivity,
    (le_max_left 1 xM).trans (le_max_left _ _), ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq hqb hs0 hs0p hMlow hNlow hMNX
    hPlo hPhi hPset hw hAdm hβsup hβnorm
  have hxm : xM ≤ x := (le_max_right 1 xM).trans ((le_max_left _ _).trans hx)
  have hxs : xS ≤ x := (le_max_left xS xr).trans ((le_max_right _ _).trans hx)
  have hxxr : xr ≤ x := (le_max_right xS xr).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL1, hcLog, hcPow⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hM : 0 < M := (Real.rpow_pos_of_pos hxpos _).trans_le hMlow
  have hN : 0 < N := (Real.rpow_pos_of_pos hxpos _).trans_le hNlow
  have hMx : M ≤ 2*x := by
    have hcN : cX ≤ 2*N := by linarith
    have hh := mul_le_mul_of_nonneg_right hcN hxpos.le
    nlinarith
  let R : ℝ := M*N*Real.log x^Bt
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hM.le hN.le) (Real.rpow_nonneg hLpos.le _)
  have hR2 : R ≤ x^(2 : ℝ) := by
    calc
      R ≤ (cX*x)*Real.log x^Bt := mul_le_mul_of_nonneg_right hMNX (Real.rpow_nonneg hLpos.le _)
      _ = x * (cX*Real.log x^Bt) := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_left hcLog hxpos.le
      _ = x^(2 : ℝ) := by norm_num [pow_two]
  have hs : (0 : ℝ) < s0 := by exact_mod_cast (show 0 < s0 by omega)
  let b : ℝ := KM * Real.log x^(1-A) / (s0 : ℝ)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hKM (Real.rpow_nonneg hLpos.le _)) hs.le
  have hMal : ∀ t ∈ Icc (-R) R, ‖Mal M q s0 χm α t‖ ≤ b := by
    intro t ht
    exact hMP x hxm M t q s0 χm α hM hMx hq hqb hs0 hs0p hAdm
      ((abs_le.mpr ht).trans hR2)
  have hP : 0 < P := by
    have hp := Real.rpow_pos_of_pos hLpos Cflat
    linarith
  have hPs : ∀ t : ℝ, ‖Ps P Pset w (t+u)‖ ≤ 2 := fun t =>
    ps_le_two P hP Pset w hPset hw (t+u)
  let g : ℝ → ℝ := fun t => ‖Nbe N q χk β t‖^2
  have hg0 : ∀ t, 0 ≤ g t := fun t => sq_nonneg _
  have hg : Continuous g := (nbe_continuous N q χk β).norm.pow 2
  obtain ⟨τ, hτ⟩ := cell_maxima g hg
  let S : Finset ℤ := (Finset.Icc ⌊-R⌋ ⌊R⌋).filter (fun n =>
    ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧ |t| ≤ R ∧
      Real.log x^(-As) < ‖Ps P Pset w (t+u)‖)
  have hS_witness : ∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧
      |t| ≤ M*N*Real.log x^Bt ∧ Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hβsup' : ∀ k : ℕ, β (k : ℤ)*χk k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2*N := by
    intro k hk
    have hbne : β (k : ℤ) ≠ 0 := by intro hz; simp [hz] at hk
    simpa using hβsup (k : ℤ) hbne
  have hβnorm' : ∀ k : ℕ, ‖β (k : ℤ)*χk k‖ ≤ Real.log x^C := by
    intro k
    calc
      ‖β (k : ℤ)*χk k‖ = ‖β (k : ℤ)‖*‖χk k‖ := norm_mul _ _
      _ ≤ ‖β (k : ℤ)‖*1 := mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χk _) (norm_nonneg _)
      _ ≤ Real.log x^C := by simpa using hβnorm (k : ℤ)
  have hSum : (∑ n ∈ S, g (τ n)) ≤ max KS 0 * Real.log x^(2*C+1) := by
    have hh := hS x hxs (M*N) P u N Pset w (fun k : ℕ => β (k : ℤ)*χk k) S τ
      (mul_pos hM hN) hMNX hPlo hPhi hPset hw hNlow hβsup' hβnorm' hS_witness
      (fun n hn => ⟨(hτ n).1, (hτ n).2.1⟩)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left KS 0) (Real.rpow_nonneg hLpos.le _))
  let F : ℝ → ℝ := fun t => if Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ then
    ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t else 0
  have hF : ∀ t, 0 ≤ F t := by intro t; dsimp [F]; split_ifs <;> positivity
  have hcell : (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := by
    apply cell_integral_bound R S F (fun n => 4*b^2*g (τ n)) hR hF
      (fun n hn => by positivity)
    intro t ht hFt
    have hgood : Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
      by_contra hh
      simp [F, hh] at hFt
    have hfloor : ⌊t⌋ ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩, ?_⟩
      exact ⟨t, Int.floor_le t, Int.lt_floor_add_one t, abs_le.mpr ht, hgood⟩
    have htcell : t ∈ Icc ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ)+1) :=
      ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    refine ⟨⌊t⌋, hfloor, htcell, ?_⟩
    have hsqPs : ‖Ps P Pset w (t+u)‖^2 ≤ 4 := by nlinarith [hPs t, norm_nonneg (Ps P Pset w (t+u))]
    have hsqMal : ‖Mal M q s0 χm α t‖^2 ≤ b^2 := by
      nlinarith [hMal t ht, norm_nonneg (Mal M q s0 χm α t)]
    have hmaxg : g t ≤ g (τ ⌊t⌋) := (hτ ⌊t⌋).2.2 t htcell
    dsimp [F]
    rw [if_pos hgood]
    calc
      ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t
          ≤ 4 * b^2 * g t := by gcongr
      _ ≤ 4 * b^2 * g (τ ⌊t⌋) := mul_le_mul_of_nonneg_left hmaxg (by positivity)
  calc
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := hcell
    _ = (4*b^2) * ∑ n ∈ S, g (τ n) := by rw [Finset.mul_sum]
    _ ≤ (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (4*KM^2*max KS 0) * Real.log x^(3-2*A+2*C) / (s0 : ℝ)^2 := by
      have hpowers : (Real.log x^(1-A))^2 * Real.log x^(2*C+1) = Real.log x^(3-2*A+2*C) := by
        rw [← Real.rpow_mul_natCast hLpos.le, ← Real.rpow_add hLpos]
        congr 1
        norm_num
        ring
      calc
        (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) =
            (4*KM^2*max KS 0) * ((Real.log x^(1-A))^2 * Real.log x^(2*C+1)) / (s0 : ℝ)^2 := by
          dsimp [b]
          ring
        _ = _ := by rw [hpowers]
end SparseWork775
end
section
open Finset
namespace ArcsALTau766
set_option maxHeartbeats 2400000 in
theorem countPairs766 (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, N / Nat.lcm d e := by
  have h1 : ∀ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (if d ∣ n ∧ e ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
    rw [hdiv, sq, Finset.card_eq_sum_ones, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : d ∣ n
    · simp only [hd, ite_true, true_and, mul_one]
    · simp [hd]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, ← Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d e)]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact Nat.lcm_dvd_iff.symm
set_option maxHeartbeats 2400000 in
theorem reciprocalLcm766 (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) ≤ ((harmonic N : ℚ) : ℝ) ^ 3 := by
  have hH : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  set g : ℕ × ℕ × ℕ → ℝ := fun x => (1 : ℝ) / ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) with hg
  have hcube : ((harmonic N : ℚ) : ℝ) ^ 3 = ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := by
    rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hg]
    ring
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    with hφ
  have hinj : Set.InjOn φ ↑(Icc 1 N ×ˢ Icc 1 N) := by
    rintro ⟨d, e⟩ _ ⟨d', e'⟩ _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hg1, hd, he⟩ := h
    have h1 : d = d' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'),
        hd, hg1]
    have h2 : e = e' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'),
        he, hg1]
    rw [h1, h2]
  have hval : ∀ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) = g (φ p) := by
    rintro ⟨d, e⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hlcm : Nat.lcm d e = Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e) := by
      have hm := Nat.gcd_mul_lcm d e
      have hd : d = Nat.gcd d e * (d / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
      have he : e = Nat.gcd d e * (e / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc Nat.gcd d e * Nat.lcm d e = d * e := hm
        _ = (Nat.gcd d e * (d / Nat.gcd d e)) * (Nat.gcd d e * (e / Nat.gcd d e)) := by
          rw [← hd, ← he]
        _ = Nat.gcd d e * (Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e)) := by ring
    simp only [hg, hφ]
    rw [hlcm]
    push_cast
    ring
  have hsub : (Icc 1 N ×ˢ Icc 1 N).image φ ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨d, e⟩, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hgd : Nat.gcd d e ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
    have hge : Nat.gcd d e ≤ e := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)
    simp only [hφ, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hgpos, by omega⟩, ⟨Nat.div_pos hgd hgpos, (Nat.div_le_self _ _).trans hp.1.2⟩,
      ⟨Nat.div_pos hge hgpos, (Nat.div_le_self _ _).trans hp.2.2⟩⟩
  have hnonneg : ∀ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), x ∉ (Icc 1 N ×ˢ Icc 1 N).image φ → 0 ≤ g x := by
    intro x _ _
    simp only [hg]
    positivity
  rw [← Finset.sum_product' (f := fun d e => (1 : ℝ) / (Nat.lcm d e : ℝ))]
  calc ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
      = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, g (φ p) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).image φ, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = ((harmonic N : ℚ) : ℝ) ^ 3 := hcube.symm
set_option maxHeartbeats 2400000 in
theorem bound766 (T : ℝ) (hT : 1 ≤ T) :
    ∑ n ∈ Icc 1 ⌊T⌋₊, ((n.divisors.card : ℝ)) ^ 2 ≤ T * (1 + Real.log T) ^ 3 := by
  set N := ⌊T⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff T |>.mpr hT
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hc : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (countPairs766 N)
    push_cast at this
    exact this
  have hHnn : (0 : ℝ) ≤ ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hHle : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log T := by
    calc ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log T := by
        gcongr
  rw [hc]
  calc ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        apply Finset.sum_le_sum; intro d _; apply Finset.sum_le_sum; intro e _
        calc ((N / Nat.lcm d e : ℕ) : ℝ) ≤ (N : ℝ) / (Nat.lcm d e : ℝ) := Nat.cast_div_le
          _ ≤ T / (Nat.lcm d e : ℝ) := by gcongr
          _ = T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by ring
    _ = T * ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _ ≤ T * ((harmonic N : ℚ) : ℝ) ^ 3 := by
        gcongr
        exact reciprocalLcm766 N
    _ ≤ T * (1 + Real.log T) ^ 3 := by
        gcongr
set_option maxHeartbeats 2400000 in
theorem tau2_766 : ArcsALPlan.Tau2 := fun T hT => by
  have h := bound766 T hT
  simpa using h
end ArcsALTau766
end
section
namespace AuditAL
set_option maxHeartbeats 2400000 in
theorem n15 : ArcsALPlan.CoefBound := CoefProof771.coefBound771
set_option maxHeartbeats 2400000 in
theorem n16 : ArcsALPlan.Tau2 := ArcsALTau766.tau2_766
set_option maxHeartbeats 2400000 in
theorem n17 : ArcsALPlan.MvMajFromCoef := MvMajProof772.main
set_option maxHeartbeats 2400000 in
theorem n9 : ArcsAL.MvMaj := MvMajRoot772.root n15 n16 n17
set_option maxHeartbeats 2400000 in
theorem n18 : ArcsALPlan.AdmBounds := ArcsALAdm766.admBounds766
set_option maxHeartbeats 2400000 in
theorem n19 : ArcsALPlan.MalPoint := MalWork773.malPoint
set_option maxHeartbeats 2400000 in
theorem n20 : ArcsALPlan.SmallPart := ArcsALSmall774.smallPart774
set_option maxHeartbeats 2400000 in
theorem n22 : ArcsALPlan.SparsePart := SparseWork775.sparsePart
set_option maxHeartbeats 2400000 in
theorem n23 : ArcsALPlan.BandSplit := Audit770Band.bandSplit
set_option maxHeartbeats 2400000 in
theorem n24 : ArcsALPlan.ArcL2FromParts := Audit770FromParts.fromParts
set_option maxHeartbeats 2400000 in
theorem n10 : ArcsAL.ArcL2 := Audit770Root.arcL2_of_parts n9 n18 n19 n20 n22 n23 n24
end AuditAL
end
section
namespace ArcsMVPlan
open ArcsMV
def Coef : Prop :=
  ∀ (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ),
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    ∃ c : ℕ → ℂ,
      (∀ t : ℝ, (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ j = dpoly N c t) ∧
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j
def Sob : Prop :=
  ∀ (N : ℕ) (a : ℕ → ℂ) (t : ℝ),
    ‖dpoly N a t‖ ^ 2 ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2),
        (‖dpoly N a s‖ ^ 2 +
          2 * ‖dpoly N a s‖ * ‖dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))) s‖)
def OffDiag : Prop :=
  ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
    ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ))
def SparseMV : Prop :=
  ∀ (P u Y η : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ) (S : Finset ℤ),
    0 < P → 0 ≤ Y → 0 < η →
    (∀ p ∈ Pset, p.Prime) → (∀ p ∈ Pset, ‖v p‖ ≤ 1) →
    1 ≤ N → (∀ p ∈ Pset, p ^ j ≤ N) →
    (∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖) →
    (S.card : ℝ) * η ^ (2 * j) ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))) *
        ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j))
def SparseArith : Prop :=
  ∀ (As B ϑ Cflat cX : ℝ), 0 < As → 0 < B → 0 < ϑ → ϑ < 1 → 1 ≤ Cflat → 0 < cX →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (X P : ℝ),
      0 < X → X ≤ cX * x → Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
      (4 * (X * Real.log x ^ B) < 2 * P →
        2 * (X * Real.log x ^ B) + 2 ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat)) ∧
      (∀ j N : ℕ, 1 ≤ j →
        (2 * P) ^ j ≤ 4 * (X * Real.log x ^ B) → 4 * (X * Real.log x ^ B) < (2 * P) ^ (j + 1) →
        1 ≤ N → (N : ℝ) ≤ 4 * (X * Real.log x ^ B) →
        3 * ((2 * (X * Real.log x ^ B) + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
              (1 + 2 * Real.log (N : ℝ))) *
            ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) ≤
          Real.exp ((2 * As + 2) * Real.log x / Cflat) * (Real.log x ^ (-As)) ^ (2 * j))
end ArcsMVPlan
end
section
namespace MV659Rows
open scoped BigOperators
set_option maxHeartbeats 2400000 in
theorem harmonic_bound (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, one_div] using harmonic_le_one_add_log N
set_option maxHeartbeats 2400000 in
theorem ordered_gap (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    1 / Real.log (y / x) ≤ y / (y - x) := by
  have hy : 0 < y := hx.trans hxy
  have hr : 1 < y / x := (lt_div_iff₀ hx).2 (by simpa using hxy)
  have hl : 0 < Real.log (y / x) := Real.log_pos hr
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  apply (div_le_div_iff₀ hl (sub_pos.mpr hxy)).2
  have hh := mul_le_mul_of_nonneg_left h (le_of_lt hy)
  field_simp [ne_of_gt hy] at hh
  nlinarith
set_option maxHeartbeats 2400000 in
theorem capped_gap (N n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnN : n ≤ N) (hmN : m ≤ N) (hne : n ≠ m) :
    1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤
      (N : ℝ) / |(n : ℝ) - (m : ℝ)| := by
  have hp (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (hvN : v ≤ N) :
      1 / |Real.log (v : ℝ) - Real.log (u : ℝ)| ≤ (N : ℝ) / |(v : ℝ) - u| := by
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have huvR : (u : ℝ) < v := by exact_mod_cast huv
    have hv0 := hu0.trans huvR
    have hg := ordered_gap (u : ℝ) (v : ℝ) hu0 huvR
    rw [Real.log_div (ne_of_gt hv0) (ne_of_gt hu0)] at hg
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hu0 huvR)), abs_of_pos (sub_pos.mpr huvR)]
    exact hg.trans (div_le_div_of_nonneg_right (by exact_mod_cast hvN) (sub_nonneg.mpr huvR.le))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [abs_sub_comm] using hp n m hn hlt hmN
  · exact hp m n hm hgt hnN
set_option maxHeartbeats 2400000 in
theorem distance_row (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m|) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  let s := (Finset.Icc 1 N).erase n
  let f := fun m : ℕ => (1 : ℝ) / |(n : ℝ) - m|
  let H := ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k
  have hnN := (Finset.mem_Icc.mp hn).2
  have hleft : (∑ m ∈ s.filter (fun m => m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => n - m)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change n - a = n - b at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hm' := (Finset.mem_filter.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : m ≤ n), abs_of_nonneg (sub_nonneg.mpr hmR)]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hright : (∑ m ∈ s.filter (fun m => ¬m < n), f m) ≤ H := by
    apply Finset.sum_le_sum_of_injOn (fun m => m - n)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - n = b - n at hab
      omega
    · intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm, hmn⟩ := Finset.mem_filter.mp hm
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
      have hmN := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm
      have hmn := (Finset.mem_filter.mp hm).2
      have hmR : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
      dsimp [f]
      rw [Nat.cast_sub (by omega : n ≤ m), abs_of_nonpos (sub_nonpos.mpr hmR), neg_sub]
    · intro k hk hnot
      exact one_div_nonneg.mpr (Nat.cast_nonneg k)
  have hH : H ≤ 1 + Real.log (N : ℝ) := harmonic_bound N
  calc
    _ = (∑ m ∈ s.filter (fun m => m < n), f m) + (∑ m ∈ s.filter (fun m => ¬m < n), f m) :=
      (Finset.sum_filter_add_sum_filter_not s (fun m => m < n) f).symm
    _ ≤ H + H := add_le_add hleft hright
    _ ≤ _ := by linarith
set_option maxHeartbeats 2400000 in
theorem off_diagonal : ArcsMVPlan.OffDiag := by
  intro N n hn
  have h : (∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) ≤
      (N : ℝ) * ∑ m ∈ (Finset.Icc 1 N).erase n, (1 : ℝ) / |(n : ℝ) - m| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hmn, hm⟩ := Finset.mem_erase.mp hm
    simpa only [mul_one_div] using capped_gap N n m
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2 (Ne.symm hmn)
  calc
    _ ≤ _ := h
    _ ≤ (N : ℝ) * (2 * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (distance_row N n hn) (Nat.cast_nonneg N)
    _ = _ := by ring
end MV659Rows
end
section
namespace MV659
open scoped BigOperators
open Complex ArcsMV
set_option maxHeartbeats 2400000 in
theorem phase_formula (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) = exp (((Real.log (n : ℝ) : ℂ) * I) * t) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  congr 1
  ring
set_option maxHeartbeats 2400000 in
theorem phase_pair (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (t : ℝ) :
    (n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I)) =
      exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [phase_formula n hn t, phase_formula m hm t, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring
set_option maxHeartbeats 2400000 in
theorem norm_exp_integral (c A B : ℝ) (hc : c ≠ 0) :
    ‖∫ t in A..B, Complex.exp (((c : ℂ) * I) * t)‖ ≤ 2 / |c| := by
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hc) I_ne_zero), norm_div]
  have hu (t : ℝ) : ‖Complex.exp (((c : ℂ) * I) * t)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hnum : ‖Complex.exp (((c : ℂ) * I) * B) -
      Complex.exp (((c : ℂ) * I) * A)‖ ≤ (2 : ℝ) := by
    calc _ ≤ ‖Complex.exp (((c : ℂ) * I) * B)‖ +
        ‖Complex.exp (((c : ℂ) * I) * A)‖ := norm_sub_le _ _
      _ = 2 := by rw [hu, hu]; norm_num
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] using div_le_div_of_nonneg_right hnum (norm_nonneg ((c : ℂ) * I))
set_option maxHeartbeats 2400000 in
theorem square_expansion (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [dpoly, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul]
  calc
    _ = (a n * (starRingEnd ℂ) (a m)) *
        ((n : ℂ) ^ ((t : ℂ) * I) * (starRingEnd ℂ) ((m : ℂ) ^ ((t : ℂ) * I))) := by ring
    _ = _ := by rw [phase_pair n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1]
end MV659
end
section
namespace MV659
noncomputable section
open scoped BigOperators
open Complex ArcsMV
set_option maxHeartbeats 2400000 in
theorem square_integral (N : ℕ) (a : ℕ → ℂ) (A B : ℝ) :
    ((∫ t in A..B, ‖dpoly N a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (a n * (starRingEnd ℂ) (a m)) *
          (∫ t in A..B, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [square_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      exact intervalIntegral.integral_const_mul _ _
    · intro m hm
      exact (by fun_prop : Continuous (fun t : ℝ =>
        (a n * (starRingEnd ℂ) (a m)) * exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).intervalIntegrable A B
  · intro n hn
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro m hm
    fun_prop
def weight (n m : ℕ) : ℝ := if n = m then 0 else 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|
set_option maxHeartbeats 2400000 in
theorem weight_symm (n m : ℕ) : weight n m = weight m n := by
  simp only [weight, eq_comm, abs_sub_comm]
set_option maxHeartbeats 2400000 in
theorem weight_row (h : ArcsMVPlan.OffDiag) (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ∑ m ∈ Finset.Icc 1 N, weight n m ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  calc
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, weight n m :=
      (Finset.sum_erase _ (by simp [weight])).symm
    _ = ∑ m ∈ (Finset.Icc 1 N).erase n, 1 / |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [weight, Ne.symm (Finset.mem_erase.mp hm).1]
    _ ≤ _ := h N n hn
set_option maxHeartbeats 2400000 in
theorem schur_sum (s : Finset ℕ) (q : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hq : ∀ n ∈ s, 0 ≤ q n) (hw : ∀ n m, w n m = w m n)
    (hr : ∀ n ∈ s, ∑ m ∈ s, w n m ≤ C) :
    ∑ n ∈ s, ∑ m ∈ s, (q n + q m) * w n m ≤ 2 * C * ∑ n ∈ s, q n := by
  have heq : (∑ n ∈ s, ∑ m ∈ s, q m * w n m) = ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hw m n]
  calc
    _ = (∑ n ∈ s, q n * ∑ m ∈ s, w n m) + (∑ n ∈ s, ∑ m ∈ s, q m * w n m) := by
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * ∑ n ∈ s, q n * ∑ m ∈ s, w n m := by rw [heq]; ring
    _ ≤ 2 * ∑ n ∈ s, q n * C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hr n hn) (hq n hn)
    _ = _ := by rw [← Finset.sum_mul]; ring
set_option maxHeartbeats 2400000 in
theorem frequency_ne (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
  intro h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : (n : ℝ) = m := (Real.strictMonoOn_log.injOn hn0 hm0) (sub_eq_zero.mp h)
  exact hne (by exact_mod_cast he)
set_option maxHeartbeats 2400000 in
theorem kernel_bound (a : ℕ → ℂ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (A T : ℝ) :
    ((a n * (starRingEnd ℂ) (a m)) *
      (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))).re ≤
      (if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
  by_cases hnm : n = m
  · subst m
    have hh : (a n).re * (a n).re + (a n).im * (a n).im = ‖a n‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      rfl
    simp only [weight, ite_true, sub_self, Complex.ofReal_zero, zero_mul,
      exp_zero, intervalIntegral.integral_const, add_sub_cancel_left,
      Complex.real_smul, mul_one, Complex.mul_re, map_mul, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_neg, sub_neg_eq_add, mul_zero, add_zero]
    rw [hh]
    exact le_of_eq (mul_comm _ _)
  · have hc := frequency_ne n m hn hm hnm
    have hi := norm_exp_integral (Real.log (n : ℝ) - Real.log (m : ℝ)) A (A + T) hc
    have hq : 2 * ‖a n‖ * ‖a m‖ ≤ ‖a n‖ ^ 2 + ‖a m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a n‖ - ‖a m‖)]
    simp only [if_neg hnm, zero_add, weight]
    calc
      _ ≤ ‖(a n * (starRingEnd ℂ) (a m)) *
        (∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ)))‖ := re_le_norm _
      _ = (‖a n‖ * ‖a m‖) * ‖∫ t in A..A + T, exp (((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * I * (t : ℂ))‖ := by
        simp only [norm_mul, Complex.norm_conj]
      _ ≤ (‖a n‖ * ‖a m‖) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (2 * ‖a n‖ * ‖a m‖) * (1 / |Real.log (n : ℝ) - Real.log (m : ℝ)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (one_div_nonneg.mpr (abs_nonneg _))
set_option maxHeartbeats 2400000 in
theorem mean_value_from_rows (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := by
  intro N a A T hT
  have he := congrArg (fun z : ℂ => Complex.reCLM z) (square_integral N a A (A + T))
  simp only [map_sum, Complex.reCLM_apply, Complex.ofReal_re] at he
  rw [he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ((if n = m then T * ‖a n‖ ^ 2 else 0) + (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m) := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro m hm
      exact kernel_bound a n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 A T
    _ = T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖a m‖ ^ 2) * weight n m := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    _ ≤ T * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        2 * (2 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
      apply add_le_add_right
      exact schur_sum _ _ _ _ (fun n hn => sq_nonneg _) weight_symm (fun n hn => weight_row h N n hn)
    _ = _ := by ring
end
end MV659
end
section
namespace MV659
set_option maxHeartbeats 2400000 in
theorem main (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := mean_value_from_rows h
end MV659
end
section
namespace SobGate663
open Complex ArcsMV MeasureTheory
set_option maxHeartbeats 2400000 in
theorem cpow_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (n : ℂ) ^ ((x : ℂ) * I))
      ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := (((hasDerivAt_id (t : ℂ)).mul_const I).const_cpow (Or.inl hn0)).comp_ofReal
  have e : (n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)) =
      (n : ℂ) ^ (id (t : ℂ) * I) * Complex.log (n : ℂ) * (1 * I) := by
    rw [← Complex.natCast_log]
    simp only [id_eq, one_mul]
    ring
  rw [e]
  exact h
set_option maxHeartbeats 2400000 in
theorem dpoly_eq_fun (N : ℕ) (a : ℕ → ℂ) :
    dpoly N a = fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I) := by
  funext s
  rfl
set_option maxHeartbeats 2400000 in
theorem dpoly_hasDerivAt (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dpoly N a)
      (dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t) t := by
  have h : HasDerivAt (fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I))
      (∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)))) t :=
    HasDerivAt.fun_sum (fun n hn =>
      (cpow_hasDerivAt n (Finset.mem_Icc.mp hn).1 t).const_mul (a n))
  have e : dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t =
      ∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) := by
    unfold dpoly
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [dpoly_eq_fun N a, e]
  exact h
set_option maxHeartbeats 2400000 in
theorem dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) :=
  continuous_iff_continuousAt.2 fun t => (dpoly_hasDerivAt N a t).continuousAt
set_option maxHeartbeats 2400000 in
theorem sob_general (F G : ℝ → ℂ) (hF : ∀ s, HasDerivAt F (G s) s) (hGc : Continuous G)
    (t : ℝ) :
    ‖F t‖ ^ 2 ≤ ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have hφ : ∀ s, HasDerivAt (fun x => ‖F x‖ ^ 2) (2 * inner ℝ (F s) (G s)) s :=
    fun s => (hF s).norm_sq
  have hφ'c : Continuous (fun s => 2 * inner ℝ (F s) (G s)) :=
    continuous_const.mul (hFc.inner hGc)
  have hφ'le : ∀ s, ‖2 * inner ℝ (F s) (G s)‖ ≤ 2 * ‖F s‖ * ‖G s‖ := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F s) (G s)) (by norm_num)
  have hAB : t - 1 / 2 ≤ t + 1 / 2 := by linarith
  have hBA : t + 1 / 2 - (t - 1 / 2) = 1 := by ring
  have hC : ∀ s ∈ Set.Icc (t - 1 / 2) (t + 1 / 2),
      ‖F t‖ ^ 2 - ‖F s‖ ^ 2 ≤
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    intro s hs
    have ht : t ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) := ⟨by linarith, by linarith⟩
    have hftc : ∫ u in s..t, 2 * inner ℝ (F u) (G u) = ‖F t‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x)
        (hφ'c.intervalIntegrable s t)
    have hsub : Set.uIoc s t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
      intro x hx
      rw [Set.mem_uIoc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt hs.1 h1, le_trans h2 ht.2⟩
      · exact ⟨lt_of_le_of_lt ht.1 h1, le_trans h2 hs.2⟩
    have h1 : ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have h2 : ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
      apply setIntegral_mono_set
      · exact (hφ'c.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact Filter.Eventually.of_forall (fun u => norm_nonneg _)
      · exact hsub.eventuallyLE
    have h3 : ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ :=
      (intervalIntegral.integral_of_le hAB).symm
    rw [← hftc]
    calc ∫ u in s..t, 2 * inner ℝ (F u) (G u)
        ≤ ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ := Real.le_norm_self _
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
  have hint1 : IntervalIntegrable (fun s => ‖F s‖ ^ 2) volume (t - 1 / 2) (t + 1 / 2) :=
    (hFc.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => 2 * ‖F s‖ * ‖G s‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    ((continuous_const.mul hFc.norm).mul hGc.norm).intervalIntegrable _ _
  have hintC : IntervalIntegrable (fun s => ‖2 * inner ℝ (F s) (G s)‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    hφ'c.norm.intervalIntegrable _ _
  have step2 : ‖F t‖ ^ 2 ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
      ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    have h := intervalIntegral.integral_mono_on hAB
      (intervalIntegrable_const (c := ‖F t‖ ^ 2))
      (hint1.add (intervalIntegrable_const
        (c := ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖)))
      (fun s hs => by have := hC s hs; linarith)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, hBA, one_smul, one_smul] at h
    exact h
  have step3 : ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ :=
    intervalIntegral.integral_mono_on hAB hintC hint2 (fun s _ => hφ'le s)
  calc ‖F t‖ ^ 2
      ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := step2
    _ ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ := by linarith
    _ = ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) :=
        (intervalIntegral.integral_add hint1 hint2).symm
set_option maxHeartbeats 2400000 in
theorem sob : ArcsMVPlan.Sob := by
  unfold ArcsMVPlan.Sob
  intro N a t
  exact sob_general (dpoly N a) (dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))))
    (dpoly_hasDerivAt N a) (dpoly_continuous N _) t
end SobGate663
end
section
namespace CoefCount664
open Finset Complex
noncomputable def coef (Pset : Finset ℕ) (v : ℕ → ℂ) (j n : ℕ) : ℂ :=
  ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ∏ i, v (x i)
set_option maxHeartbeats 2400000 in
theorem prod_natCast_cpow {ι : Type*} (s : Finset ι) (g : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((g i : ℂ) ^ z) = ((∏ i ∈ s, g i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih, Nat.cast_mul, natCast_mul_natCast_cpow]
set_option maxHeartbeats 2400000 in
theorem pow_sum_eq (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ) (z : ℂ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ z) ^ j =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ z := by
  rw [← Fin.prod_const j, prod_univ_sum (fun _ : Fin j => Pset) (fun _ p => v p * (p : ℂ) ^ z)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_natCast_cpow]
set_option maxHeartbeats 2400000 in
theorem norm_coef_le (Pset : Finset ℕ) (v : ℕ → ℂ) (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j n : ℕ) :
    ‖coef Pset v j n‖ ≤
      (((Fintype.piFinset fun _ : Fin j => Pset).filter (fun x => ∏ i, x i = n)).card : ℝ) := by
  unfold coef
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, ‖∏ i, v (x i)‖
      ≤ ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n, (1 : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        have hx' := Fintype.mem_piFinset.1 (mem_filter.1 hx).1
        rw [norm_prod]
        exact prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hv _ (hx' i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
set_option maxHeartbeats 2400000 in
theorem fiber_card_le (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j : ℕ) (x : Fin j → ℕ)
    (hx : x ∈ Fintype.piFinset fun _ : Fin j => Pset) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i)).card
      ≤ j.factorial := by
  classical
  have key : (Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = ∏ i, x i) ⊆
      (univ : Finset (Equiv.Perm (Fin j))).image (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ) := by
    intro y hy
    rw [mem_filter, Fintype.mem_piFinset] at hy
    rw [Fintype.mem_piFinset] at hx
    have hxp : ∀ p ∈ List.ofFn x, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hx i)
    have hyp : ∀ p ∈ List.ofFn y, p.Prime := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact hP _ (hy.1 i)
    have h1 := Nat.primeFactorsList_unique (Fin.prod_ofFn x) hxp
    have h2 := Nat.primeFactorsList_unique ((Fin.prod_ofFn y).trans hy.2) hyp
    have hperm : List.Perm (List.ofFn y) (List.ofFn x) := h2.trans h1.symm
    have hs : y ∘ Tuple.sort y = x ∘ Tuple.sort x :=
      List.ofFn_injective <|
        (((Tuple.sort y).ofFn_comp_perm y).trans
          (hperm.trans ((Tuple.sort x).ofFn_comp_perm x).symm)).eq_of_pairwise'
          (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
          (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
    rw [mem_image]
    refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, mem_univ _, ?_⟩
    funext i
    have h := congrFun hs ((Tuple.sort y)⁻¹ i)
    have hi : (Tuple.sort y) ((Tuple.sort y)⁻¹ i) = i := by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, hi] at h
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    exact h.symm
  calc _ ≤ ((univ : Finset (Equiv.Perm (Fin j))).image
          (fun σ : Equiv.Perm (Fin j) => x ∘ ⇑σ)).card := card_le_card key
    _ ≤ (univ : Finset (Equiv.Perm (Fin j))).card := card_image_le
    _ = j.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
set_option maxHeartbeats 2400000 in
theorem fiber_card_le' (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (j n : ℕ) :
    ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).card
      ≤ j.factorial := by
  classical
  by_cases h : ((Fintype.piFinset fun _ : Fin j => Pset).filter (fun y => ∏ i, y i = n)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hxn := (mem_filter.1 hx).2
    have := fiber_card_le Pset hP j x (mem_filter.1 hx).1
    rw [hxn] at this
    exact this
  · rw [not_nonempty_iff_eq_empty.1 h, card_empty]; exact Nat.zero_le _
set_option maxHeartbeats 2400000 in
theorem coef_l2 (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) (v : ℕ → ℂ)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (j N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2 ≤ (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
  classical
  have hr : ∀ n, (((Fintype.piFinset fun _ : Fin j => Pset).filter
      (fun y => ∏ i, y i = n)).card : ℝ) ≤ j.factorial := fun n => by
    exact_mod_cast fiber_card_le' Pset hP j n
  calc ∑ n ∈ Icc 1 N, ‖coef Pset v j n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 N, (((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i = n)).card : ℝ) * (j.factorial : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have h1 := norm_coef_le Pset v hv j n
        have h0 := norm_nonneg (coef Pset v j n)
        rw [sq]
        exact (mul_le_mul h1 h1 h0 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hr n) (Nat.cast_nonneg _))
    _ = (j.factorial : ℝ) * ((((Fintype.piFinset fun _ : Fin j => Pset).filter
          (fun y => ∏ i, y i ∈ Icc 1 N)).card : ℕ) : ℝ) := by
        rw [← sum_mul, mul_comm, ← sum_card_fiberwise_eq_card_filter
          (Fintype.piFinset fun _ : Fin j => Pset) (Icc 1 N) (fun y => ∏ i, y i), Nat.cast_sum]
    _ ≤ (j.factorial : ℝ) * (((Fintype.piFinset fun _ : Fin j => Pset).card : ℕ) : ℝ) := by
        gcongr
        exact filter_subset _ _
    _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j := by
        rw [Fintype.card_piFinset_const]; push_cast; ring
end CoefCount664
end
section
namespace CoefProof664
open Finset Complex CoefCount664
set_option maxHeartbeats 2400000 in
theorem identity_of_mapsTo (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hmap : ∀ x ∈ Fintype.piFinset (fun _ : Fin j => Pset), ∏ i, x i ∈ Icc 1 N) (t : ℝ) :
    (∑ p ∈ Pset, v p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = ArcsMV.dpoly N (coef Pset v j) t := by
  classical
  rw [pow_sum_eq, ArcsMV.dpoly]
  unfold coef
  symm
  calc ∑ n ∈ Icc 1 N, (∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          ∏ i, v (x i)) * (n : ℂ) ^ ((t : ℂ) * I)
      = ∑ n ∈ Icc 1 N, ∑ x ∈ (Fintype.piFinset fun _ : Fin j => Pset) with ∏ i, x i = n,
          (∏ i, v (x i)) * ((∏ i, x i : ℕ) : ℂ) ^ ((t : ℂ) * I) := by
        refine sum_congr rfl fun n _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]
    _ = _ := sum_fiberwise_of_maps_to hmap _
set_option maxHeartbeats 2400000 in
theorem coef_frozen : ArcsMVPlan.Coef := by
  intro Pset v j N hP hv hN1 hN
  refine ⟨coef Pset v j, fun t => identity_of_mapsTo Pset v j N (fun x hx => ?_) t,
    coef_l2 Pset hP v hv j N⟩
  rw [Fintype.mem_piFinset] at hx
  rw [mem_Icc]
  refine ⟨Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (hP _ (hx i)).ne_zero), ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hN1
  · obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup Pset ⟨x ⟨0, hj⟩, hx ⟨0, hj⟩⟩ id
    calc ∏ i, x i ≤ (Pset.sup id) ^ (univ : Finset (Fin j)).card :=
          prod_le_pow_card _ _ _ fun i _ => le_sup (f := id) (hx i)
      _ = p ^ j := by rw [card_univ, Fintype.card_fin, hsup]; rfl
      _ ≤ N := hN p hp
end CoefProof664
end
section
namespace MVptsProof666
open MeasureTheory
set_option maxHeartbeats 2400000 in
theorem half_intervals_disjoint (s t : ℝ) (h : 1 ≤ |s - t|) :
    Disjoint (Set.Ioc (s - 1/2) (s + 1/2)) (Set.Ioc (t - 1/2) (t + 1/2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_abs.mp h with h | h <;> rcases hx with ⟨hx1,hx2⟩ <;>
    rcases hy with ⟨hy1,hy2⟩ <;> linarith
set_option maxHeartbeats 2400000 in
theorem sum_half_integrals (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (T0 T : ℝ) (pts : Finset ℝ) (hT : 0 ≤ T)
    (hmem : ∀ t ∈ pts, T0 ≤ t ∧ t ≤ T0 + T)
    (hsep : ∀ t ∈ pts, ∀ t' ∈ pts, t ≠ t' → 1 ≤ |t - t'|) :
    (∑ t ∈ pts, ∫ x in (t - 1/2)..(t + 1/2), f x) ≤
      ∫ x in (T0 - 1/2)..(T0 + T + 1/2), f x := by
  have hdis : (↑pts : Set ℝ).Pairwise
      (Function.onFun Disjoint (fun t => Set.Ioc (t - 1/2) (t + 1/2))) := by
    intro s hs t ht hst
    exact half_intervals_disjoint s t (hsep s hs t ht hst)
  have hsub : (⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2)) ⊆
      Set.Ioc (T0 - 1/2) (T0 + T + 1/2) := by
    apply Set.iUnion_subset
    intro t
    apply Set.iUnion_subset
    intro ht x hx
    rcases hmem t ht with ⟨hlo, hhi⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    _ = ∑ t ∈ pts, ∫ x in Set.Ioc (t - 1/2) (t + 1/2), f x := by
      apply Finset.sum_congr rfl
      intro t ht
      exact intervalIntegral.integral_of_le (by linarith)
    _ = ∫ x in ⋃ t ∈ pts, Set.Ioc (t - 1/2) (t + 1/2), f x :=
      (integral_biUnion_finset pts (fun _ _ => measurableSet_Ioc) hdis
        (fun _ _ => hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).symm
    _ ≤ ∫ x in Set.Ioc (T0 - 1/2) (T0 + T + 1/2), f x :=
      setIntegral_mono_set
        (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hsub)
    _ = _ := (intervalIntegral.integral_of_le (by linarith)).symm
end MVptsProof666
end
section
namespace MVptsProof666
open MeasureTheory ArcsMV
set_option maxHeartbeats 2400000 in
theorem continuous_dpoly (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
  exact continuous_const.mul
    ((Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl hn0))
set_option maxHeartbeats 2400000 in
theorem derivative_energy (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ‖a n * (Complex.I * (Real.log (n : ℝ) : ℂ))‖ ^ 2) ≤
      (Real.log (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg n), one_mul, mul_pow]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg N)).2
          (Real.log_le_log hn0 hnN')) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring
set_option maxHeartbeats 2400000 in
theorem cauchy_interval (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (A B : ℝ) (hAB : A ≤ B) :
    (∫ t in A..B, ‖F t‖ * ‖G t‖) ≤
      Real.sqrt (∫ t in A..B, ‖F t‖ ^ 2) *
      Real.sqrt (∫ t in A..B, ‖G t‖ ^ 2) := by
  have hf : MemLp (fun t => ‖F t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable).2
    exact (hF.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg : MemLp (fun t => ‖G t‖) 2 (volume.restrict (Set.Ioc A B)) := by
    apply (memLp_two_iff_integrable_sq hG.norm.aestronglyMeasurable).2
    exact (hG.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall (fun t => norm_nonneg (F t)))
    (Filter.Eventually.of_forall (fun t => norm_nonneg (G t)))
    (by simpa using hf) (by simpa using hg)
  simpa only [intervalIntegral.integral_of_le hAB, Real.rpow_two,
    ← Real.sqrt_eq_rpow] using h
set_option maxHeartbeats 2400000 in
theorem sqrt_product_bound (X Y C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hX : X ≤ C) (hY : Y ≤ L ^ 2 * C) :
    Real.sqrt X * Real.sqrt Y ≤ L * C := by
  calc
    _ ≤ Real.sqrt C * Real.sqrt (L ^ 2 * C) :=
      mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = L * C := by
      rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
      calc
        Real.sqrt C * (L * Real.sqrt C) = L * (Real.sqrt C * Real.sqrt C) := by ring
        _ = L * C := by rw [Real.mul_self_sqrt hC]
end MVptsProof666
end
section
namespace MVptsProof666
open ArcsMV
set_option maxHeartbeats 2400000 in
theorem main (hmv : ArcsMV.MV) (hsob : ArcsMVPlan.Sob) : ArcsMV.MVpts := by
  intro N a T0 T pts hT hmem hsep
  let b : ℕ → ℂ := fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))
  let L : ℝ := Real.log (N : ℝ)
  let C : ℝ := T + 1 + 4 * (N : ℝ) * (1 + L)
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hAB : T0 - 1/2 ≤ T0 + T + 1/2 := by linarith
  have hlen : T0 - 1/2 + (T + 1) = T0 + T + 1/2 := by ring
  have hF := continuous_dpoly N a
  have hG := continuous_dpoly N b
  have hIF : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a t‖ ^ 2) ≤ C * E := by
    have h := hmv N a (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    exact h
  have hIG : (∫ t in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N b t‖ ^ 2) ≤
      L ^ 2 * (C * E) := by
    have h := hmv N b (T0 - 1/2) (T + 1) (by linarith)
    rw [hlen] at h
    calc
      _ ≤ C * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := h
      _ ≤ C * (L ^ 2 * E) := mul_le_mul_of_nonneg_left (derivative_energy N a) hC
      _ = _ := by ring
  have hcross : (∫ t in (T0 - 1/2)..(T0 + T + 1/2),
      ‖dpoly N a t‖ * ‖dpoly N b t‖) ≤ L * (C * E) := by
    exact (cauchy_interval _ _ hF hG _ _ hAB).trans
      (sqrt_product_bound _ _ (C * E) L (mul_nonneg hC hE) hL hIF hIG)
  let f : ℝ → ℝ := fun t => ‖dpoly N a t‖ ^ 2 + 2 * ‖dpoly N a t‖ * ‖dpoly N b t‖
  have hf : Continuous f := (hF.norm.pow 2).add ((continuous_const.mul hF.norm).mul hG.norm)
  have hfn : ∀ t, 0 ≤ f t := by intro t; dsimp [f]; positivity
  calc
    _ ≤ ∑ t ∈ pts, ∫ s in (t - 1/2)..(t + 1/2), f s := by
      apply Finset.sum_le_sum
      intro t ht
      exact hsob N a t
    _ ≤ ∫ s in (T0 - 1/2)..(T0 + T + 1/2), f s :=
      sum_half_integrals f hf hfn T0 T pts hT hmem hsep
    _ = (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ ^ 2) +
        2 * (∫ s in (T0 - 1/2)..(T0 + T + 1/2), ‖dpoly N a s‖ * ‖dpoly N b s‖) := by
      dsimp [f]
      have hi1 : IntervalIntegrable (fun s => ‖dpoly N a s‖ ^ 2)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        (hF.norm.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => 2 * ‖dpoly N a s‖ * ‖dpoly N b s‖)
          MeasureTheory.volume (T0 - 1/2) (T0 + T + 1/2) :=
        ((continuous_const.mul hF.norm).mul hG.norm).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * E + 2 * (L * (C * E)) := add_le_add hIF (mul_le_mul_of_nonneg_left hcross (by norm_num))
    _ = _ := by dsimp [C, E, L]; ring
end MVptsProof666
end
section
namespace SparseArith667
open Filter
open scoped Topology
set_option maxHeartbeats 2400000 in
theorem pow_ratio_limit (t : ℝ) (ht : t < 1) :
    Tendsto (fun L : ℝ => L ^ t / L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 - t by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [show -(1 - t) = t - 1 by ring, Real.rpow_sub_one hL.ne']
set_option maxHeartbeats 2400000 in
theorem eventual_budget (A B t C d : ℝ) (hA : 0 < A) (ht : t < 1) (hC : 0 < C) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      2 ≤ L ∧ 2 ≤ Real.log L ∧
      L + B * Real.log L + d ≤ 2 * L ∧
      Real.log 3 + L ^ t ≤ (2 * A + 2) * L / C ∧
      ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L := by
  have hl : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc (c : ℝ) : Tendsto (fun L : ℝ => c / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi : Tendsto (fun L : ℝ => (4 * Real.log 2) / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp := pow_ratio_limit t ht
  have hU : Tendsto (fun L : ℝ => B * (Real.log L / L) + d / L) atTop (𝓝 0) := by
    simpa using (hl.const_mul B).add (hc d)
  have hS : Tendsto (fun L : ℝ => Real.log 3 / L + L ^ t / L) atTop (𝓝 0) := by
    simpa using (hc (Real.log 3)).add hp
  have hE : Tendsto (fun L : ℝ =>
      (((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
        ((2 * A + 1) * d + C * Real.log 420) / L) +
        (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) atTop (𝓝 0) := by
    simpa using (((hl.const_mul _).add (hc _)).add hi).add (hp.const_mul C)
  have hspos : 0 < (2 * A + 2) / C := div_pos (by linarith) hC
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    hU.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hS.eventually_lt_const hspos,
    hE.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with L hL hell hu hs he
  have hLp : 0 < L := by linarith
  have hellp : 0 < Real.log L := by linarith
  refine ⟨hL, hell, ?_, ?_, ?_⟩
  · have hu' := (mul_le_mul_of_nonneg_right hu.le hLp.le)
    have hid : (B * (Real.log L / L) + d / L) * L = B * Real.log L + d := by
      field_simp
    rw [hid, one_mul] at hu'
    linarith
  · have hs' := mul_le_mul_of_nonneg_right hs.le hLp.le
    have hid : (Real.log 3 / L + L ^ t / L) * L = Real.log 3 + L ^ t := by
      field_simp
    rw [hid] at hs'
    convert! hs' using 1 <;> ring
  · have he' := mul_le_mul_of_nonneg_right he.le hLp.le
    have hid :
        ((((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
          ((2 * A + 1) * d + C * Real.log 420) / L) +
          (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) * L =
        ((2 * A + 1) * B + 2 * C) * Real.log L +
          ((2 * A + 1) * d + C * Real.log 420) +
          4 * Real.log 2 * L / Real.log L + C * L ^ t := by
      field_simp
      <;> ring
    simpa only [hid, one_mul] using he'
end SparseArith667
end
section
namespace SparseArith667
set_option maxHeartbeats 2400000 in
theorem log_budget (A B t C d L U s q r : ℝ) (j : ℕ)
    (hA : 0 < A) (hC : 1 ≤ C) (hl : 2 ≤ Real.log L)
    (hUdef : U = L + B * Real.log L + d) (hU : U ≤ 2 * L)
    (hs : s ≤ U) (hq : C * Real.log L ≤ q) (hqu : q ≤ L ^ t + Real.log 2)
    (hqr : q = Real.log 2 + r)
    (hjl : (j : ℝ) * q ≤ s) (hju : s < ((j : ℝ) + 1) * q)
    (hE : ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L) :
    Real.log 210 + s + 2 * Real.log L +
      (j : ℝ) * Real.log L + (j : ℝ) * q - 2 * (j : ℝ) * r ≤
      (2 * A + 2) * L / C - 2 * A * (j : ℝ) * Real.log L := by
  have hCp : 0 < C := by linarith
  have hlp : 0 < Real.log L := by linarith
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjp : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlead : (j : ℝ) * C * Real.log L ≤ U := by
    calc
      (j : ℝ) * C * Real.log L = (j : ℝ) * (C * Real.log L) := by ring
      _ ≤ (j : ℝ) * q := mul_le_mul_of_nonneg_left hq hjp
      _ ≤ U := hjl.trans hs
  have hlead' := mul_le_mul_of_nonneg_left hlead (show 0 ≤ 2 * A + 1 by linarith)
  have herr : 2 * Real.log 2 * C * (j : ℝ) ≤ 4 * Real.log 2 * L / Real.log L := by
    apply (le_div_iff₀ hlp).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hlead.trans hU) (show 0 ≤ 2 * Real.log 2 by positivity)]
  have hround := mul_le_mul_of_nonneg_left hju.le hCp.le
  have hqu' := mul_le_mul_of_nonneg_left hqu hCp.le
  have hlog : Real.log 420 = Real.log 210 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (210 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hCp).mpr
  rw [hlog] at hE
  rw [hUdef] at hlead'
  rw [hqr] at hround hqu'
  rw [hqr]
  nlinarith
set_option maxHeartbeats 2400000 in
theorem factorial_bound (j : ℕ) (L : ℝ) (hj : (j : ℝ) ≤ L) :
    (j.factorial : ℝ) ≤ L ^ j := by
  calc
    (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    _ ≤ L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg j) hj j
set_option maxHeartbeats 2400000 in
theorem prefactor_bound (L T : ℝ) (N : ℕ) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hN : (N : ℝ) ≤ T) (hlog : 0 ≤ Real.log (N : ℝ))
    (hlogu : Real.log (N : ℝ) ≤ 2 * L) :
    3 * ((T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) ≤ 210 * T * L ^ 2 := by
  have hT0 : 0 ≤ T := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hfirst : T / 2 + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 14 * T * L := by
    have hm := mul_le_mul hN (show 1 + Real.log (N : ℝ) ≤ 1 + 2 * L by linarith)
      (show 0 ≤ 1 + Real.log (N : ℝ) by linarith) hT0
    nlinarith [mul_le_mul_of_nonneg_left hL hT0]
  have hsecond : 1 + 2 * Real.log (N : ℝ) ≤ 5 * L := by linarith
  have hm := mul_le_mul hfirst hsecond
    (show 0 ≤ 1 + 2 * Real.log (N : ℝ) by linarith)
    (show 0 ≤ 14 * T * L by positivity)
  nlinarith
set_option maxHeartbeats 2400000 in
theorem power_log (L T P : ℝ) (j : ℕ) (hL : 0 < L) (hT : 0 < T) (hP : 0 < P) :
    Real.log (210 * T * L ^ 2 * (L ^ j * (2 * P) ^ j / P ^ (2 * j))) =
      Real.log 210 + Real.log T + 2 * Real.log L +
        (j : ℝ) * Real.log L + (j : ℝ) * Real.log (2 * P) -
        2 * (j : ℝ) * Real.log P := by
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  repeat' rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hP.ne']
  ring
end SparseArith667
end
section
namespace SparseArith667
set_option maxHeartbeats 2400000 in
theorem sparse_arith : ArcsMVPlan.SparseArith := by
  intro A B t C c hA hB _ht0 ht hC hc
  let d : ℝ := max 0 (Real.log (4 * c))
  have hCp : 0 < C := by linarith
  obtain ⟨L0, hL0⟩ := eventual_budget A B t C d hA ht hCp
  refine ⟨Real.exp L0, ?_⟩
  intro x hx X P hX hXx hPl hPu
  have hxpos : 0 < x := (Real.exp_pos L0).trans_le hx
  let L : ℝ := Real.log x
  have hLlower : L0 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  obtain ⟨hL2, hl2, hU, hSmall, hE⟩ := hL0 L hLlower
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlpos : 0 < Real.log L := by linarith
  have hPpos : 0 < P := by
    have hh := (Real.rpow_pos_of_pos hLpos C).trans_le hPl
    linarith
  have hP1 : 1 ≤ P := by
    have hh := (Real.self_le_rpow_of_one_le hL1 hC).trans hPl
    linarith
  have hqlo : C * Real.log L ≤ Real.log (2 * P) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hLpos C) hPl
    rwa [Real.log_rpow hLpos] at hh
  have hqeq : Real.log (2 * P) = Real.log 2 + Real.log P :=
    Real.log_mul (by norm_num) hPpos.ne'
  have hqu : Real.log (2 * P) ≤ L ^ t + Real.log 2 := by
    rw [hqeq]
    linarith
  let T : ℝ := 4 * (X * L ^ B)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTlog : Real.log T ≤ L + B * Real.log L + d := by
    have hh := Real.log_le_log hX hXx
    rw [Real.log_mul hc.ne' hxpos.ne'] at hh
    have hd : Real.log (4 * c) ≤ d := le_max_right _ _
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hc.ne'] at hd
    dsimp [T]
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
      Real.log_mul hX.ne' (Real.rpow_pos_of_pos hLpos B).ne', Real.log_rpow hLpos]
    change Real.log X ≤ Real.log c + L at hh
    linarith
  constructor
  · intro hsmall
    have htriv : 2 * (X * L ^ B) + 2 ≤ 3 * P := by
      change 4 * (X * L ^ B) < 2 * P at hsmall
      linarith
    apply htriv.trans
    apply (Real.log_le_iff_le_exp (show 0 < 3 * P by positivity)).mp
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hPpos.ne']
    have hh : Real.log 3 + Real.log P ≤ Real.log 3 + L ^ t := by linarith
    exact hh.trans hSmall
  · intro j N _hj hpowlo hpowup hNone hN
    change (2 * P) ^ j ≤ T at hpowlo
    change T < (2 * P) ^ (j + 1) at hpowup
    change (N : ℝ) ≤ T at hN
    have hT1 : 1 ≤ T := (one_le_pow₀ (show 1 ≤ 2 * P by linarith)).trans hpowlo
    have hjq : (j : ℝ) * Real.log (2 * P) ≤ Real.log T := by
      simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by positivity) j) hpowlo
    have hsq : Real.log T < ((j : ℝ) + 1) * Real.log (2 * P) := by
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_lt_log hTpos hpowup
    have hjCl : (j : ℝ) * C * Real.log L ≤ 2 * L := by
      have hh := mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hjL : (j : ℝ) ≤ L := by
      have hCl : 2 ≤ C * Real.log L := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hCl (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNone
    have hNpos : (0 : ℝ) < N := by linarith
    have hln : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlnu : Real.log (N : ℝ) ≤ 2 * L :=
      (Real.log_le_log hNpos hN).trans (hTlog.trans hU)
    have hpre := prefactor_bound L T N hL1 hT1 hN hln hlnu
    have hTdiv : T / 2 = 2 * (X * L ^ B) := by dsimp [T]; ring
    rw [hTdiv] at hpre
    have hfrac : (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) ≤
        L ^ j * (2 * P) ^ j / P ^ (2 * j) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factorial_bound j L hjL) (by positivity)) (by positivity)
    have hprod := mul_le_mul hpre hfrac (by positivity)
      (show 0 ≤ 210 * T * L ^ 2 by positivity)
    apply hprod.trans
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [power_log L T P j hLpos hTpos hPpos,
      Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow, Real.log_rpow hLpos]
    push_cast
    have hh := log_budget A B t C d L (L + B * Real.log L + d)
      (Real.log T) (Real.log (2 * P)) (Real.log P) j
      hA hC hl2 rfl hU hTlog hqlo hqu hqeq hjq hsq hE
    convert! hh using 1 <;> ring
end SparseArith667
end
section
namespace SparseCount672
set_option maxHeartbeats 2400000 in
theorem interval_card (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ)
    (hS : ∀ n ∈ S, ∃ t : ℝ,
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y) :
    (S.card : ℝ) ≤ 2 * Y + 2 := by
  have hsub : S ⊆ Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋ := by
    intro n hn
    obtain ⟨t, hnt, htn, ht⟩ := hS n hn
    obtain ⟨htlo, hthi⟩ := abs_le.mp ht
    exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (by linarith),
      Int.le_floor.mpr (hnt.trans hthi)⟩
  have hab : ⌊-Y - 1⌋ ≤ ⌊Y⌋ := Int.floor_mono (by linarith : -Y - 1 ≤ Y)
  have hc : ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) =
      (⌊Y⌋ : ℝ) - (⌊-Y - 1⌋ : ℝ) := by
    exact_mod_cast Int.card_Ioc_of_le _ _ hab
  have hfhi := Int.floor_le Y
  have hflo := Int.lt_floor_add_one (-Y - 1)
  have hcard : (S.card : ℝ) ≤ ((Finset.Ioc ⌊-Y - 1⌋ ⌊Y⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hc] at hcard
  linarith
set_option maxHeartbeats 2400000 in
theorem positive_finset_card (q : ℝ) (hq : 0 ≤ q) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ q) : (A.card : ℝ) ≤ q := by
  have hsub : A ⊆ Finset.Icc 1 ⌊q⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(hA a ha).1, (Nat.le_floor_iff hq).mpr (hA a ha).2⟩
  have hc : A.card ≤ ⌊q⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (show (A.card : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast hc).trans (Nat.floor_le hq)
set_option maxHeartbeats 2400000 in
theorem cutoff (q T : ℝ) (hq : 1 < q) (hT : q ≤ T) (A : Finset ℕ)
    (hA : ∀ a ∈ A, (a : ℝ) ≤ q) :
    ∃ j N : ℕ, 1 ≤ j ∧ q ^ j ≤ T ∧ T < q ^ (j + 1) ∧
      1 ≤ N ∧ (N : ℝ) ≤ T ∧ (∀ a ∈ A, a ^ j ≤ N) := by
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near (hq.le.trans hT) hq
  have hj : 1 ≤ j := by
    by_contra hj
    have hj0 : j = 0 := by omega
    subst j
    have hbad : T < q := by simpa using hjhi
    exact hbad.not_ge hT
  have hqj : 1 ≤ q ^ j := one_le_pow₀ hq.le
  refine ⟨j, ⌊q ^ j⌋₊, hj, hjlo, hjhi, ?_, (Nat.floor_le (by positivity)).trans hjlo, ?_⟩
  · exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using hqj)
  · intro a ha
    apply (Nat.le_floor_iff (by positivity)).mpr
    simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg a) (hA a ha) j
end SparseCount672
end
section
namespace SparseCount672
set_option maxHeartbeats 2400000 in
theorem sparse_count (hMV : ArcsMVPlan.SparseMV) (hArith : ArcsMVPlan.SparseArith) :
    ArcsMV.SparseCount := by
  intro As B θ C c hAs hB hθ0 hθ1 hC hc
  obtain ⟨xA, hxA⟩ := hArith As B θ C c hAs hB hθ0 hθ1 hC hc
  refine ⟨max xA (Real.exp 2), ?_⟩
  intro x hx X P u Pset v S hX hXx hPl hPu hPset hv hS
  have hxA' : xA ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hL2 : 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hq2 : 2 ≤ 2 * P := hL2.trans
    ((Real.self_le_rpow_of_one_le (by linarith) hC).trans hPl)
  have hPpos : 0 < P := by linarith
  have hY : 0 ≤ X * Real.log x ^ B := by positivity
  have hη : 0 < Real.log x ^ (-As) := Real.rpow_pos_of_pos hLpos _
  obtain ⟨hsmall, hmain⟩ := hxA x hxA' X P hX hXx hPl hPu
  by_cases hcase : 4 * (X * Real.log x ^ B) < 2 * P
  · apply (interval_card (X * Real.log x ^ B) hY S ?_).trans (hsmall hcase)
    intro n hn
    obtain ⟨t, hnt, htn, ht, _⟩ := hS n hn
    exact ⟨t, hnt, htn, ht⟩
  · obtain ⟨j, N, hj, hjlo, hjhi, hN1, hN, hsupport⟩ :=
      cutoff (2 * P) (4 * (X * Real.log x ^ B)) (by linarith)
        (le_of_not_gt hcase) Pset (fun p hp => (hPset p hp).2.2.le)
    have hcard : (Pset.card : ℝ) ≤ 2 * P :=
      positive_finset_card (2 * P) (by linarith) Pset
        (fun p hp => ⟨(hPset p hp).1.one_le, (hPset p hp).2.2.le⟩)
    have hbound := hMV P u (X * Real.log x ^ B) (Real.log x ^ (-As))
      Pset v j N S hPpos hY hη (fun p hp => (hPset p hp).1)
      (fun p _ => hv p) hN1 hsupport hS
    have hscalar := hmain j N hj hjlo hjhi hN1 hN
    let K : ℝ := (2 * (X * Real.log x ^ B) + 1 +
      4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hcoef : (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) ≤
        (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg Pset.card) hcard j) (Nat.cast_nonneg _)
    have hcoef0 : 0 ≤ (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by positivity
    have hbridge : 2 * K * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j)) ≤
        3 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) := by
      calc
        _ ≤ 2 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hK hcoef0]
    have htotal := hbound.trans (hbridge.trans hscalar)
    exact (mul_le_mul_iff_left₀ (pow_pos hη (2 * j))).mp htotal
end SparseCount672
end
section
namespace SparseMV671
open Finset Complex ArcsMV
set_option maxHeartbeats 2400000 in
theorem shifted_power (P u t : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j : ℕ)
    (hprime : ∀ p ∈ Pset, p.Prime) :
    Ps P Pset v (t + u) ^ j = ((P : ℂ)⁻¹) ^ j *
      (∑ p ∈ Pset, (v p * (p : ℂ) ^ ((u : ℂ) * I)) *
        (p : ℂ) ^ ((t : ℂ) * I)) ^ j := by
  unfold Ps
  rw [mul_pow]
  congr 2
  refine sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  rw [ofReal_add, add_mul, cpow_add _ _ hp0]
  ring
set_option maxHeartbeats 2400000 in
theorem normalized_coefficients (hCoef : ArcsMVPlan.Coef)
    (P u : ℝ) (Pset : Finset ℕ) (v : ℕ → ℂ) (j N : ℕ)
    (hP : 0 < P) (hprime : ∀ p ∈ Pset, p.Prime)
    (hv : ∀ p ∈ Pset, ‖v p‖ ≤ 1) (hN : 1 ≤ N)
    (hsize : ∀ p ∈ Pset, p ^ j ≤ N) :
    ∃ a : ℕ → ℂ, (∀ t : ℝ, Ps P Pset v (t + u) ^ j = dpoly N a t) ∧
      ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 ≤
        (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
  let w : ℕ → ℂ := fun p => v p * (p : ℂ) ^ ((u : ℂ) * I)
  have hw : ∀ p ∈ Pset, ‖w p‖ ≤ 1 := by
    intro p hp
    dsimp [w]
    rw [norm_mul, norm_natCast_cpow_of_pos (hprime p hp).pos]
    simpa using hv p hp
  obtain ⟨c, hc, hE⟩ := hCoef Pset w j N hprime hw hN hsize
  let q : ℂ := ((P : ℂ)⁻¹) ^ j
  refine ⟨fun n => q * c n, ?_, ?_⟩
  · intro t
    rw [shifted_power P u t Pset v j hprime]
    change q * (∑ p ∈ Pset, w p * (p : ℂ) ^ ((t : ℂ) * I)) ^ j = _
    rw [hc]
    simp only [dpoly, mul_sum, mul_assoc]
  · have hq : ‖q‖ ^ 2 = (P ^ (2 * j))⁻¹ := by
      dsimp [q]
      rw [norm_pow, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hP]
      rw [← pow_mul, mul_comm j 2, inv_pow]
    calc
      ∑ n ∈ Icc 1 N, ‖q * c n‖ ^ 2 =
          ‖q‖ ^ 2 * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
            simp only [norm_mul, mul_pow, mul_sum]
      _ ≤ ‖q‖ ^ 2 * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) := by
        rw [hq, div_eq_mul_inv, mul_comm]
set_option maxHeartbeats 2400000 in
theorem witness_energy (η : ℝ) (z : ℂ) (j : ℕ) (hη : 0 ≤ η) (hz : η ≤ ‖z‖) :
    η ^ (2 * j) ≤ ‖z ^ j‖ ^ 2 := by
  rw [norm_pow, ← pow_mul, mul_comm j 2]
  exact pow_le_pow_left₀ hη hz _
end SparseMV671
end
section
namespace SparseMV671
open Finset ArcsMV
set_option maxHeartbeats 2400000 in
theorem parity_separated (n m : ℤ) (t s : ℝ)
    (hnt : (n : ℝ) ≤ t) (htn : t < (n : ℝ) + 1)
    (hms : (m : ℝ) ≤ s) (hsm : s < (m : ℝ) + 1)
    (hne : n ≠ m) (hpar : n % 2 = m % 2) : 1 < |t - s| := by
  have hd : 2 ≤ n - m ∨ 2 ≤ m - n := by omega
  rcases hd with hd | hd
  · have hd' : (2 : ℝ) ≤ (n : ℝ) - m := by exact_mod_cast hd
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hd' : (2 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast hd
    rw [abs_of_nonpos (by linarith)]
    linarith
set_option maxHeartbeats 2400000 in
theorem parity_sum_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y)
    (hpar : ∀ n ∈ S, ∀ m ∈ S, n % 2 = m % 2) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      (2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ)) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have hinj : Set.InjOn τ S := by
    intro n hn m hm heq
    by_contra hne
    have ht := parity_separated n m (τ n) (τ m) (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hne (hpar n hn m hm)
    rw [heq, sub_self, abs_zero] at ht
    linarith
  rw [← sum_image (f := fun t => ‖dpoly N a t‖ ^ 2) hinj]
  apply hMV N a (-Y) (2 * Y) (S.image τ) (by linarith)
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    have hnY := abs_le.1 (hτ n hn).2.2
    constructor <;> linarith
  · intro t ht s hs hne
    obtain ⟨n, hn, rfl⟩ := mem_image.1 ht
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hs
    have hnm : n ≠ m := fun h => hne (congrArg τ h)
    exact (parity_separated n m _ _ (hτ n hn).1 (hτ n hn).2.1
      (hτ m hm).1 (hτ m hm).2.1 hnm (hpar n hn m hm)).le
set_option maxHeartbeats 2400000 in
theorem all_points_bound (hMV : MVpts) (N : ℕ) (a : ℕ → ℂ)
    (Y : ℝ) (hY : 0 ≤ Y) (S : Finset ℤ) (τ : ℤ → ℝ)
    (hτ : ∀ n ∈ S, (n : ℝ) ≤ τ n ∧ τ n < (n : ℝ) + 1 ∧ |τ n| ≤ Y) :
    ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 ≤
      2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (1 + 2 * Real.log (N : ℝ))) * ∑ k ∈ Icc 1 N, ‖a k‖ ^ 2 := by
  classical
  have h0 := parity_sum_bound hMV N a Y hY (S.filter (fun n => n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      exact (mem_filter.1 hn).2.trans (mem_filter.1 hm).2.symm)
  have h1 := parity_sum_bound hMV N a Y hY (S.filter (fun n => ¬ n % 2 = 0)) τ
    (fun n hn => hτ n (mem_filter.1 hn).1) (by
      intro n hn m hm
      have hn0 := (mem_filter.1 hn).2
      have hm0 := (mem_filter.1 hm).2
      omega)
  have hsum := sum_filter_add_sum_filter_not (s := S) (p := fun n => n % 2 = 0)
    (f := fun n => ‖dpoly N a (τ n)‖ ^ 2)
  nlinarith
end SparseMV671
end
section
namespace SparseMV671
open Finset ArcsMV
set_option maxHeartbeats 2400000 in
theorem main (hMV : MVpts) (hCoef : ArcsMVPlan.Coef) : ArcsMVPlan.SparseMV := by
  classical
  intro P u Y η Pset v j N S hP hY hη hprime hv hN hsize hS
  obtain ⟨a, ha, hE⟩ := normalized_coefficients hCoef P u Pset v j N hP hprime hv hN hsize
  have hex : ∀ n : ℤ, ∃ t : ℝ, n ∈ S →
      (n : ℝ) ≤ t ∧ t < (n : ℝ) + 1 ∧ |t| ≤ Y ∧ η < ‖Ps P Pset v (t + u)‖ := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨t, ht⟩ := hS n hn
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose τ hτ using hex
  have hlow : (S.card : ℝ) * η ^ (2 * j) ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
    calc
      (S.card : ℝ) * η ^ (2 * j) = ∑ _n ∈ S, η ^ (2 * j) := by simp
      _ ≤ ∑ n ∈ S, ‖dpoly N a (τ n)‖ ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [← ha]
        exact witness_energy η _ j hη.le (hτ n hn).2.2.2.le
  have hupper := all_points_bound hMV N a Y hY S τ
    (fun n hn => ⟨(hτ n hn).1, (hτ n hn).2.1, (hτ n hn).2.2.1⟩)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hfactor : 0 ≤ 2 * ((2 * Y + 1 + 4 * (N : ℝ) * (1 + Real.log (N : ℝ))) *
      (1 + 2 * Real.log (N : ℝ))) := by positivity
  exact hlow.trans (hupper.trans (mul_le_mul_of_nonneg_left hE hfactor))
end SparseMV671
end
section
namespace AuditMV
set_option maxHeartbeats 2400000 in
theorem n36 : ArcsMVPlan.OffDiag := MV659Rows.off_diagonal
set_option maxHeartbeats 2400000 in
theorem n4 : ArcsMV.MV := MV659.main n36
set_option maxHeartbeats 2400000 in
theorem n29 : ArcsMVPlan.Sob := SobGate663.sob
set_option maxHeartbeats 2400000 in
theorem n28 : ArcsMVPlan.Coef := CoefProof664.coef_frozen
set_option maxHeartbeats 2400000 in
theorem n5 : ArcsMV.MVpts := MVptsProof666.main n4 n29
set_option maxHeartbeats 2400000 in
theorem n38 : ArcsMVPlan.SparseArith := SparseArith667.sparse_arith
set_option maxHeartbeats 2400000 in
theorem n37 : ArcsMVPlan.SparseMV := SparseMV671.main n5 n28
set_option maxHeartbeats 2400000 in
theorem n6 : ArcsMV.SparseCount := SparseCount672.sparse_count n37 n38
end AuditMV
end
section
namespace ArcsZSPlan
open ArcsMV ArcsZS
def Dual : Prop :=
  ∀ (I : Finset ℤ) (t : ℤ → ℝ) (K : Finset ℕ) (b : ℕ → ℂ) (M : ℝ),
    (∀ k ∈ K, 1 ≤ k) → 0 ≤ M →
    (∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤ M) →
    ∑ i ∈ I, ‖∑ k ∈ K, b k * (k : ℂ) ^ ((t i : ℂ) * Complex.I)‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2
def Sep : Prop :=
  ∀ (A : Finset ℤ) (t : ℤ → ℝ) (R : ℝ) (n : ℤ), n ∈ A →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    ∑ m ∈ A.erase n, 1 / |t n - t m| ≤ 3 * (1 + Real.log (2 * R + 1))
def ClassBound : Prop :=
  ∀ (cz Cz x1 : ℝ), ZAt (1 / 6) 2 cz Cz x1 →
  ∀ (x N' R : ℝ) (β : ℕ → ℂ) (A : Finset ℤ) (t : ℤ → ℝ),
    x1 ≤ x → 1 ≤ x → x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ R → 2 * R + 2 ≤ x ^ (2 : ℝ) →
    (∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') →
    (∀ m ∈ A, |(m : ℝ)| ≤ R) →
    (∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|) →
    (∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1) →
    ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2 ≤
      ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2
def S2Arith : Prop :=
  ∀ (cz Cz As B Cb Cflat cX : ℝ), 0 < cz → 0 ≤ Cz → 0 < As → 0 < B → 0 ≤ Cb → 0 < cX → 1 ≤ Cflat →
    6 * (2 * As + 2) / cz ≤ Cflat →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      1 ≤ x ∧ 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) ∧
      ∀ N' s : ℝ, x ^ (1 / 6 : ℝ) ≤ N' → 0 ≤ s → s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) →
        3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
              Cz * s * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 ≤
          K * Real.log x ^ (2 * Cb + 1)
end ArcsZSPlan
end
section
namespace ZsCB684
open ArcsMV ArcsZS ArcsZSPlan
set_option maxHeartbeats 2400000 in
theorem C_nonneg_of_ZAt {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ZAt at hZ
  have hx1 : x1 ≤ max x1 1 := le_max_left _ _
  have hx : (1 : ℝ) ≤ max x1 1 := le_max_right _ _
  have hNpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : (1 : ℝ) ≤ |(1 : ℝ)| := by simp
  have hux : |(1 : ℝ)| ≤ (max x1 1) ^ (2 : ℝ) := by
    rw [abs_one]; exact Real.one_le_rpow hx (by norm_num)
  have h := hZ (max x1 1) hx1 ((max x1 1) ^ (1 / 6 : ℝ)) 1 ((max x1 1) ^ (1 / 6 : ℝ)) 0 le_rfl hu1 hux
    le_rfl (by linarith)
  have hempty : Finset.Icc ⌈(max x1 1) ^ (1 / 6 : ℝ)⌉₊ ⌊(0 : ℝ)⌋₊ = ∅ := by
    rw [Nat.floor_zero]
    apply Finset.Icc_eq_empty_of_lt
    exact Nat.ceil_pos.mpr hNpos
  rw [hempty, Finset.sum_empty, norm_zero, abs_one, div_one] at h
  have hpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz) := by
    have := Real.rpow_nonneg hNpos.le (1 - cz)
    linarith
  by_contra hneg
  replace hneg : Cz < 0 := lt_of_not_ge hneg
  have : Cz * ((max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz)) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos
  linarith
set_option maxHeartbeats 2400000 in
theorem card_support_le {N' : ℝ} (hN0 : 0 < N') :
    (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
  rw [Nat.card_Icc]
  have h1 : (⌊2 * N'⌋₊ : ℝ) ≤ 2 * N' := Nat.floor_le (by linarith)
  have h2 : N' < (⌊N'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N'
  rcases le_or_gt (⌊N'⌋₊ + 1) (⌊2 * N'⌋₊ + 1) with hle | hlt
  · rw [Nat.cast_sub hle]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le hlt.le]
    simp only [CharP.cast_eq_zero]
    linarith
set_option maxHeartbeats 2400000 in
theorem dpoly_eq_support {N' : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (s : ℝ) :
    dpoly ⌊2 * N'⌋₊ β s =
      ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((s : ℂ) * Complex.I) := by
  unfold dpoly
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, zero_mul]
set_option maxHeartbeats 2400000 in
theorem sum_support_le {N' : ℝ} (β : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro _ _ _
    positivity
set_option maxHeartbeats 2400000 in
theorem sep_bounds {A : Finset ℤ} {t : ℤ → ℝ} {R : ℝ}
    (hAR : ∀ m ∈ A, |(m : ℝ)| ≤ R)
    (hA3 : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → 3 ≤ |m - m'|)
    (ht : ∀ m ∈ A, (m : ℝ) ≤ t m ∧ t m ≤ (m : ℝ) + 1)
    {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    2 ≤ |t i - t j| ∧ |t i - t j| ≤ 2 * R + 1 := by
  have h3 := hA3 i hi j hj hij
  obtain ⟨ti1, ti2⟩ := ht i hi
  obtain ⟨tj1, tj2⟩ := ht j hj
  have hiR := hAR i hi
  have hjR := hAR j hj
  rw [abs_le] at hiR hjR
  constructor
  · rcases le_abs.mp h3 with h | h
    · have h' : (3 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith))
    · have h' : (3 : ℝ) ≤ -((i : ℝ) - (j : ℝ)) := by exact_mod_cast h
      exact le_abs.mpr (Or.inr (by linarith))
  · rw [abs_le]
    constructor <;> linarith
set_option maxHeartbeats 2400000 in
theorem classBound_of (h1 : ArcsZSPlan.Dual) (h2 : ArcsZSPlan.Sep) : ArcsZSPlan.ClassBound := by
  intro cz Cz x1 hZ x N' R β A t hx1 hx hN hR hRx hβ hAR hA3 ht
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt hZ
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  unfold ArcsZS.ZAt at hZ
  unfold ArcsZSPlan.Dual at h1
  unfold ArcsZSPlan.Sep at h2
  have hlog : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) +
      Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) := by positivity
    have : 0 ≤ Cz * (A.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  have hrow : ∀ i ∈ A, ∑ j ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
      (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
      (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
    intro i hi
    rw [← Finset.add_sum_erase A _ hi]
    have hdiag : ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t i : ℝ) : ℂ) * Complex.I)‖ ≤ N' + 1 := by
      simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact card_support_le hN0
    have hoff : ∀ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := by
      intro j hj
      obtain ⟨hji, hjA⟩ := Finset.mem_erase.mp hj
      obtain ⟨hu2, huR⟩ := sep_bounds hAR hA3 ht hi hjA (Ne.symm hji)
      have hZ' := hZ x hx1 N' (t i - t j) ((⌊N'⌋₊ + 1 : ℕ) : ℝ) (2 * N') hN (by linarith)
        (by linarith) (by push_cast; exact (Nat.lt_floor_add_one N').le) le_rfl
      rw [Nat.ceil_natCast] at hZ'
      rw [mul_one_div]
      exact hZ'
    have e1 : ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) =
        Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := by
      rw [Finset.mul_sum]
      have : Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) = ∑ j ∈ A.erase i, Cz * N' ^ (1 - cz) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hSep := h2 A t R i hi ht hA3 hAR
    have hcard : ((A.erase i).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_erase_le
    have hoffsum : ∑ j ∈ A.erase i, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊,
        (k : ℂ) ^ (((t i - t j : ℝ) : ℂ) * Complex.I)‖ ≤
        Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
      calc _ ≤ ∑ j ∈ A.erase i, Cz * (N' * (1 / |t i - t j|) + N' ^ (1 - cz)) := Finset.sum_le_sum hoff
        _ = Cz * N' * ∑ j ∈ A.erase i, 1 / |t i - t j| + Cz * ((A.erase i).card : ℝ) * N' ^ (1 - cz) := e1
        _ ≤ Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hSep (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hCz) hrp
    linarith
  have hD := h1 A t (Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊) β
    ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz))
    (fun k hk => by simp only [Finset.mem_Icc] at hk; omega) hM0 hrow
  calc ∑ m ∈ A, ‖dpoly ⌊2 * N'⌋₊ β (t m)‖ ^ 2
      = ∑ m ∈ A, ‖∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, β k * (k : ℂ) ^ ((t m : ℂ) * Complex.I)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro m _
        rw [dpoly_eq_support hN0 hβ]
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := hD
    _ ≤ ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * R + 1))) + Cz * (A.card : ℝ) * N' ^ (1 - cz)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_support_le β) hM0
end ZsCB684
end
section
open scoped ComplexConjugate
open Finset
namespace DualProof689
set_option maxHeartbeats 2400000 in
lemma norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
set_option maxHeartbeats 2400000 in
lemma power_pair (k : ℕ) (hk : 1 ≤ k) (u v : ℝ) :
    (k : ℂ) ^ (((u - v : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) ^ ((u : ℂ) * Complex.I) *
        conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : (k : ℂ).arg ≠ Real.pi := by
    have h : (k : ℂ).arg = 0 := by
      simp
    rw [h]
    exact ne_of_lt Real.pi_pos
  have hc : (k : ℂ) ^ (-((v : ℂ) * Complex.I)) =
      conj ((k : ℂ) ^ ((v : ℂ) * Complex.I)) := by
    simpa using Complex.cpow_conj (k : ℂ) ((v : ℂ) * Complex.I) harg
  rw [← hc, ← Complex.cpow_add _ _ hk0]
  congr 1
  push_cast
  ring
set_option maxHeartbeats 2400000 in
lemma gram_expand {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 =
      (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := by
  have h : (∑ k ∈ K, (∑ i ∈ I, c i * a i k) *
      conj (∑ j ∈ I, c j * a j k)) =
      ∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k)) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have h' := congrArg Complex.re h
  simpa only [Complex.re_sum, ← norm_sq_re] using h'
set_option maxHeartbeats 2400000 in
lemma gram_norm_symm {α β : Type*} (K : Finset β) (a : α → β → ℂ) (i j : α) :
    ‖∑ k ∈ K, a i k * conj (a j k)‖ =
      ‖∑ k ∈ K, a j k * conj (a i k)‖ := by
  have h : (∑ k ∈ K, a i k * conj (a j k)) =
      conj (∑ k ∈ K, a j k * conj (a i k)) := by
    simp only [map_sum, map_mul, Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h, Complex.norm_conj]
set_option maxHeartbeats 2400000 in
lemma schur {α : Type*} (I : Finset α) (g : α → α → ℝ) (x : α → ℝ) (M : ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (hsym : ∀ i j, g i j = g j i)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, g i j ≤ M) :
    ∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j ≤ M * ∑ i ∈ I, (x i) ^ 2 := by
  have hpoint : (∑ i ∈ I, ∑ j ∈ I, x i * x j * g i j) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((x i)^2 * g i j + (x j)^2 * g i j) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (x i - x j)) (hg i j)
    nlinarith
  have hswap : (∑ i ∈ I, ∑ j ∈ I, (x j)^2 * g i j) =
      ∑ i ∈ I, ∑ j ∈ I, (x i)^2 * g i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hcollapse : (∑ i ∈ I, ∑ j ∈ I,
      ((x i)^2 * g i j + (x j)^2 * g i j) / 2) =
      ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.mul_sum]
    ring
  calc
    _ ≤ ∑ i ∈ I, (x i)^2 * (∑ j ∈ I, g i j) := hpoint.trans_eq hcollapse
    _ ≤ ∑ i ∈ I, (x i)^2 * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring
set_option maxHeartbeats 2400000 in
lemma adjoint_bound {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (c : α → ℂ) (M : ℝ)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ k ∈ K, ‖∑ i ∈ I, c i * a i k‖ ^ 2 ≤ M * ∑ i ∈ I, ‖c i‖ ^ 2 := by
  calc
    _ = (∑ i ∈ I, ∑ j ∈ I, c i * conj (c j) *
        (∑ k ∈ K, a i k * conj (a j k))).re := gram_expand I K a c
    _ ≤ ∑ i ∈ I, ∑ j ∈ I,
        ‖c i‖ * ‖c j‖ * ‖∑ k ∈ K, a i k * conj (a j k)‖ := by
      simp only [Complex.re_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa only [norm_mul, Complex.norm_conj] using
        Complex.re_le_norm (c i * conj (c j) * (∑ k ∈ K, a i k * conj (a j k)))
    _ ≤ _ := schur I (fun i j => ‖∑ k ∈ K, a i k * conj (a j k)‖)
      (fun i => ‖c i‖) M (fun _ _ => norm_nonneg _) (gram_norm_symm K a) hrow
set_option maxHeartbeats 2400000 in
lemma finite_dual {α β : Type*} (I : Finset α) (K : Finset β)
    (a : α → β → ℂ) (b : β → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, ‖∑ k ∈ K, a i k * conj (a j k)‖ ≤ M) :
    ∑ i ∈ I, ‖∑ k ∈ K, b k * a i k‖ ^ 2 ≤ M * ∑ k ∈ K, ‖b k‖ ^ 2 := by
  let A : α → ℂ := fun i => ∑ k ∈ K, b k * a i k
  let c : β → ℂ := fun k => ∑ i ∈ I, conj (A i) * a i k
  let S : ℝ := ∑ i ∈ I, ‖A i‖ ^ 2
  let B : ℝ := ∑ k ∈ K, ‖b k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hid : (∑ k ∈ K, b k * c k) = ∑ i ∈ I, A i * conj (A i) := by
    dsimp [c]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [A]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hreal : S = (∑ k ∈ K, b k * c k).re := by
    rw [hid, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => norm_sq_re (A i))
  have hle : S ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ := by
    rw [hreal]
    calc
      _ ≤ ‖∑ k ∈ K, b k * c k‖ := Complex.re_le_norm _
      _ ≤ ∑ k ∈ K, ‖b k * c k‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have hT : 0 ≤ ∑ k ∈ K, ‖b k‖ * ‖c k‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq : S^2 ≤ B * (∑ k ∈ K, ‖c k‖^2) := by
    calc
      _ ≤ (∑ k ∈ K, ‖b k‖ * ‖c k‖)^2 := by nlinarith
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq K (fun k => ‖b k‖) (fun k => ‖c k‖)
  have hc : (∑ k ∈ K, ‖c k‖^2) ≤ M * S := by
    simpa only [c, S, Complex.norm_conj] using
      adjoint_bound I K a (fun i => conj (A i)) M hrow
  have hsq2 : S^2 ≤ B * (M * S) :=
    hsq.trans (mul_le_mul_of_nonneg_left hc hB)
  change S ≤ M * B
  by_cases hzero : S = 0
  · rw [hzero]
    exact mul_nonneg hM hB
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    nlinarith
set_option maxHeartbeats 2400000 in
theorem dual : ArcsZSPlan.Dual := by
  intro I t K b M hK hM hrow
  apply finite_dual I K (fun i k => (k : ℂ) ^ ((t i : ℂ) * Complex.I)) b M hM
  intro i hi
  convert! hrow i hi using 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact (power_pair k (hK k hk) (t i) (t j)).symm
end DualProof689
end
section
namespace S2ArithGateF693
open Real Filter Asymptotics
set_option maxHeartbeats 2400000 in
theorem evB (B cX : ℝ) (hcX : 0 < cX) :
    ∀ᶠ x in atTop, 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) := by
  have hc : (0 : ℝ) < 1 / (4 * cX) := div_pos one_pos (by linarith)
  have h1 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound hc
  filter_upwards [h1, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hx0 : 0 ≤ x := by linarith
  simp only [Real.rpow_one, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg hx0] at hx
  have hLB : Real.log x ^ B ≤ 1 / (4 * cX) * x := le_trans (le_abs_self _) hx
  have hcX0 : cX ≠ 0 := ne_of_gt hcX
  have key : cX * x * Real.log x ^ B ≤ x ^ 2 / 4 := by
    calc cX * x * Real.log x ^ B ≤ cX * x * (1 / (4 * cX) * x) :=
          mul_le_mul_of_nonneg_left hLB (mul_nonneg hcX.le hx0)
      _ = x ^ 2 / 4 := by field_simp
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  rw [Real.rpow_two]
  linarith
set_option maxHeartbeats 2400000 in
theorem alg (Cz N' L T Q s w : ℝ) (hCz : 0 ≤ Cz) (hN : 1 ≤ N') (hL : 1 ≤ L) (hT : T ≤ 2 * L)
    (hQ : 0 ≤ Q) (hsw : s * w ≤ N') :
    3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q)) / N' ^ 2 ≤
      (12 + 60 * Cz) * (Q * L) := by
  have hNpos : 0 < N' := by linarith
  rw [div_le_iff₀ (pow_pos hNpos 2)]
  have hCzN : 0 ≤ Cz * N' := mul_nonneg hCz hNpos.le
  have h1 : Cz * N' * (3 * (1 + T)) ≤ Cz * N' * (3 * (1 + 2 * L)) := by
    apply mul_le_mul_of_nonneg_left _ hCzN
    linarith
  have h2 : Cz * s * w ≤ Cz * N' := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsw hCz
  have h3 : 0 ≤ (L - 1) * N' := mul_nonneg (by linarith) hNpos.le
  have h4 : 0 ≤ (L - 1) * (Cz * N') := mul_nonneg (by linarith) hCzN
  have hbr : N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w ≤ N' * ((2 + 10 * Cz) * L) := by
    nlinarith [h1, h2, h3, h4]
  have hsec : (N' + 1) * Q ≤ 2 * N' * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ
    linarith
  have hsec0 : 0 ≤ (N' + 1) * Q := mul_nonneg (by linarith) hQ
  have hbr0 : 0 ≤ N' * ((2 + 10 * Cz) * L) :=
    mul_nonneg hNpos.le (mul_nonneg (by linarith) (by linarith))
  calc 3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q))
      ≤ 3 * ((N' * ((2 + 10 * Cz) * L)) * (2 * N' * Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hbr hsec hsec0 hbr0
    _ = (12 + 60 * Cz) * (Q * L) * N' ^ 2 := by ring
set_option maxHeartbeats 2400000 in
theorem s2arith : ArcsZSPlan.S2Arith := by
  intro cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCflat hC
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp (evB B cX hcX)
  refine ⟨12 + 60 * Cz, max x1 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx1 x (le_trans (le_max_left _ _) hx)
  have hb2 : 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ 2 := by
    have h := hb
    rw [Real.rpow_two] at h
    exact h
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx1' : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log x := by linarith
  refine ⟨hx1', hb, ?_⟩
  clear hb hx1
  intro N' s hN' hs0 hs
  have hx6 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1' (by norm_num)
  have hN1 : 1 ≤ N' := le_trans hx6 hN'
  have hNpos : 0 < N' := by linarith
  have hCpos : 0 < Cflat := by linarith
  have h6 : 6 * (2 * As + 2) ≤ Cflat * cz := (div_le_iff₀ hcz).mp hC
  have hexp : (2 * As + 2) * Real.log x / Cflat ≤ cz * Real.log x / 6 := by
    rw [div_le_iff₀ hCpos]
    nlinarith [mul_le_mul_of_nonneg_left h6 hL0]
  have hsN : s ≤ N' ^ cz := by
    calc s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) := hs
      _ ≤ Real.exp (cz * Real.log x / 6) := Real.exp_le_exp.mpr hexp
      _ = (x ^ (1 / 6 : ℝ)) ^ cz := by
          rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos]
          congr 1
          ring
      _ ≤ N' ^ cz := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hN' hcz.le
  have hu : s * N' ^ (1 - cz) ≤ N' := by
    calc s * N' ^ (1 - cz) ≤ N' ^ cz * N' ^ (1 - cz) :=
          mul_le_mul_of_nonneg_right hsN (Real.rpow_nonneg hNpos.le _)
      _ = N' := by
          rw [← Real.rpow_add hNpos, show cz + (1 - cz) = (1 : ℝ) by ring, Real.rpow_one]
  have hLB0 : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hprod : 0 ≤ cX * x * Real.log x ^ B := mul_nonneg (mul_nonneg hcX.le hxpos.le) hLB0
  have hpos3 : 0 < 2 * (cX * x * Real.log x ^ B + 1) + 1 := by linarith
  have hT : Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ 2 * Real.log x := by
    calc Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ Real.log (x ^ 2) :=
          Real.log_le_log hpos3 (by linarith)
      _ = 2 * Real.log x := by
          rw [Real.log_pow]
          norm_num
  have hpow : Real.log x ^ (2 * Cb + 1) = Real.log x ^ (2 * Cb) * Real.log x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hpow]
  exact alg Cz N' (Real.log x) _ _ s (N' ^ (1 - cz)) hCz hN1 hL hT
    (Real.rpow_nonneg hL0 _) hu
end S2ArithGateF693
end
section
namespace ZsS2C684
open ArcsMV ArcsZS ArcsZSPlan
set_option maxHeartbeats 2400000 in
theorem C_nonneg_of_ZAt' {cz Cz x1 : ℝ} (hZ : ZAt (1 / 6) 2 cz Cz x1) : 0 ≤ Cz := by
  unfold ArcsZS.ZAt at hZ
  have hx1 : x1 ≤ max x1 1 := le_max_left _ _
  have hx : (1 : ℝ) ≤ max x1 1 := le_max_right _ _
  have hNpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : (1 : ℝ) ≤ |(1 : ℝ)| := by simp
  have hux : |(1 : ℝ)| ≤ (max x1 1) ^ (2 : ℝ) := by
    rw [abs_one]; exact Real.one_le_rpow hx (by norm_num)
  have h := hZ (max x1 1) hx1 ((max x1 1) ^ (1 / 6 : ℝ)) 1 ((max x1 1) ^ (1 / 6 : ℝ)) 0 le_rfl hu1 hux
    le_rfl (by linarith)
  have hempty : Finset.Icc ⌈(max x1 1) ^ (1 / 6 : ℝ)⌉₊ ⌊(0 : ℝ)⌋₊ = ∅ := by
    rw [Nat.floor_zero]
    apply Finset.Icc_eq_empty_of_lt
    exact Nat.ceil_pos.mpr hNpos
  rw [hempty, Finset.sum_empty, norm_zero, abs_one, div_one] at h
  have hpos : 0 < (max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz) := by
    have := Real.rpow_nonneg hNpos.le (1 - cz)
    linarith
  by_contra hneg
  replace hneg : Cz < 0 := lt_of_not_ge hneg
  have : Cz * ((max x1 1) ^ (1 / 6 : ℝ) + ((max x1 1) ^ (1 / 6 : ℝ)) ^ (1 - cz)) < 0 :=
    mul_neg_of_neg_of_pos hneg hpos
  linarith
set_option maxHeartbeats 2400000 in
theorem beta_sum_le {N' Mb : ℝ} (hN0 : 0 < N') {β : ℕ → ℂ}
    (hβ : ∀ k : ℕ, β k ≠ 0 → N' < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N') (hβb : ∀ k : ℕ, ‖β k‖ ≤ Mb) :
    ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Mb ^ 2 := by
  have hsub : Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ ⊆ Finset.Icc 1 ⌊2 * N'⌋₊ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hzero : ∀ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, k ∉ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊ → ‖β k‖ ^ 2 = 0 := by
    intro k hk hkK
    have hb : β k = 0 := by
      by_contra hne
      apply hkK
      have h1 := (hβ k hne).1
      have h2 : ⌊N'⌋₊ < k := (Nat.floor_lt hN0.le).mpr h1
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [hb, norm_zero]
    norm_num
  rw [← Finset.sum_subset hsub hzero]
  have hcard : (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) ≤ N' + 1 := by
    rw [Nat.card_Icc]
    have h1 : (⌊2 * N'⌋₊ : ℝ) ≤ 2 * N' := Nat.floor_le (by linarith)
    have h2 : N' < (⌊N'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N'
    rcases le_or_gt (⌊N'⌋₊ + 1) (⌊2 * N'⌋₊ + 1) with hle | hlt
    · rw [Nat.cast_sub hle]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le hlt.le]
      simp only [CharP.cast_eq_zero]
      linarith
  have hM0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hβb 0)
  calc ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, ‖β k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊, Mb ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have := hβb k
        gcongr
    _ = (((Finset.Icc (⌊N'⌋₊ + 1) ⌊2 * N'⌋₊).card : ℕ) : ℝ) * Mb ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N' + 1) * Mb ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
set_option maxHeartbeats 2400000 in
theorem s2_of (h1 : ArcsZSPlan.ClassBound) (h2 : ArcsZSPlan.S2Arith) : ArcsZS.S2 := by
  intro hSC cz Cz x1 hcz hZ As B ϑ Cb Cflat cX hAs hB hϑ hϑ1 hCb hcX hCf hCf6
  have hCz : 0 ≤ Cz := C_nonneg_of_ZAt' hZ
  unfold ArcsMV.SparseCount at hSC
  unfold ArcsZSPlan.S2Arith at h2
  unfold ArcsZSPlan.ClassBound at h1
  obtain ⟨xS, hxS⟩ := hSC As B ϑ Cflat cX hAs hB hϑ hϑ1 hCf hcX
  obtain ⟨K0, xA, hxA⟩ := h2 cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCf hCf6
  refine ⟨K0, max (max xS xA) x1, ?_⟩
  intro x hx X P u N' Pset v β S τ hX0 hXc hP1 hP2 hPset hv hN hβ hβb hSw hτ
  have hxS' : xS ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxA' : xA ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1' : x1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hRx, hfin⟩ := hxA x hxA'
  have hcard := hxS x hxS' X P u Pset v S hX0 hXc hP1 hP2 hPset hv hSw
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hN1 : 1 ≤ N' := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hN0 : 0 < N' := by linarith
  have hLB : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hR0 : 0 ≤ cX * x * Real.log x ^ B + 1 := by
    have : 0 ≤ cX * x * Real.log x ^ B := by positivity
    linarith
  have hSR : ∀ n ∈ S, |(n : ℝ)| ≤ cX * x * Real.log x ^ B + 1 := by
    intro n hn
    obtain ⟨t, ht1, ht2, ht3, -⟩ := hSw n hn
    have : X * Real.log x ^ B ≤ cX * x * Real.log x ^ B := mul_le_mul_of_nonneg_right hXc hLB
    rw [abs_le] at ht3 ⊢
    constructor <;> linarith [ht3.1, ht3.2]
  have hpow : (Real.log x ^ Cb) ^ 2 = Real.log x ^ (2 * Cb) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num [mul_comm]
  have hBsum : ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 ≤ (N' + 1) * Real.log x ^ (2 * Cb) := by
    rw [← hpow]
    exact beta_sum_le hN0 hβ hβb
  have hBsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : 0 ≤ Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - cz) := Real.rpow_nonneg hN0.le _
  have hbr0 : 0 ≤ (N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
      Cz * (S.card : ℝ) * N' ^ (1 - cz) := by
    have : 0 ≤ Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) := by positivity
    have : 0 ≤ Cz * (S.card : ℝ) * N' ^ (1 - cz) := by positivity
    linarith
  have hclass : ∀ r ∈ Finset.Ico (0 : ℤ) 3,
      ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
        ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 := by
    intro r _
    have hAS : S.filter (fun n => n % 3 = r) ⊆ S := Finset.filter_subset _ _
    have hCBr := h1 cz Cz x1 hZ x N' (cX * x * Real.log x ^ B + 1) β (S.filter (fun n => n % 3 = r)) τ
      hx1' hx1 hN hR0 hRx hβ
      (fun m hm => hSR m (hAS hm))
      (fun m hm m' hm' hne => by
        rw [Finset.mem_filter] at hm hm'
        rw [le_abs]
        omega)
      (fun m hm => hτ m (hAS hm))
    refine le_trans hCBr (mul_le_mul_of_nonneg_right ?_ hBsum0)
    have hcA : ((S.filter (fun n => n % 3 = r)).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card hAS
    have : Cz * ((S.filter (fun n => n % 3 = r)).card : ℝ) * N' ^ (1 - cz) ≤
        Cz * (S.card : ℝ) * N' ^ (1 - cz) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcA hCz) hrp
    linarith
  have hsplit : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      ∑ r ∈ Finset.Ico (0 : ℤ) 3, ∑ n ∈ S.filter (fun n => n % 3 = r), ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 := by
    symm
    apply Finset.sum_fiberwise_of_maps_to (g := fun n : ℤ => n % 3)
    intro n _
    rw [Finset.mem_Ico]
    omega
  have htot : ∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 ≤
      3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) := by
    rw [hsplit]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) 3,
          ((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2 :=
          Finset.sum_le_sum hclass
      _ = 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
            Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ∑ k ∈ Finset.Icc 1 ⌊2 * N'⌋₊, ‖β k‖ ^ 2) := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          norm_num
          left
          change ((3:ℕ):ℝ) = 3
          norm_num
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hBsum hbr0
  have hnorm : ∑ n ∈ S, ‖((N' : ℂ))⁻¹ * dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2 =
      (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    field_simp
  have hfin' := hfin N' (S.card : ℝ) hN (Nat.cast_nonneg _) hcard
  rw [hnorm]
  calc (∑ n ∈ S, ‖dpoly ⌊2 * N'⌋₊ β (τ n)‖ ^ 2) / N' ^ 2
      ≤ 3 * (((N' + 1) + Cz * N' * (3 * (1 + Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1))) +
          Cz * (S.card : ℝ) * N' ^ (1 - cz)) * ((N' + 1) * Real.log x ^ (2 * Cb))) / N' ^ 2 := by
        apply div_le_div_of_nonneg_right htot (by positivity)
    _ ≤ K0 * Real.log x ^ (2 * Cb + 1) := hfin'
end ZsS2C684
end
section
namespace SepGateF692
open Finset
set_option maxHeartbeats 2400000 in
theorem side_le (S : Finset ℤ) (f : ℤ → ℝ) (g : ℤ → ℕ) (K : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hinj : Set.InjOn g (S : Set ℤ))
    (hpos : ∀ m ∈ S, 1 ≤ g m) (hle : ∀ m ∈ S, g m ≤ K)
    (hf : ∀ m ∈ S, f m ≤ c / (g m : ℝ)) :
    ∑ m ∈ S, f m ≤ c * (harmonic K : ℝ) := by
  calc ∑ m ∈ S, f m ≤ ∑ m ∈ S, c / (g m : ℝ) := sum_le_sum hf
    _ = ∑ j ∈ S.image g, c / (j : ℝ) := (sum_image (f := fun j : ℕ => c / (j : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Icc 1 K, c / (j : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
          exact mem_Icc.mpr ⟨hpos m hm, hle m hm⟩
        · intro j _ _
          positivity
    _ = c * (harmonic K : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        push_cast
        rw [div_eq_mul_inv]
set_option maxHeartbeats 2400000 in
theorem sep : ArcsZSPlan.Sep := by
  intro A t R n hn ht hsep hR
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR n hn)
  have hcast : ∀ m : ℤ, (((n - m).natAbs : ℕ) : ℝ) = |(n : ℝ) - (m : ℝ)| := by
    intro m
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  have key : ∀ m ∈ A.erase n, 1 / |t n - t m| ≤ (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
    intro m hm
    obtain ⟨hmn, hmA⟩ := mem_erase.mp hm
    have h3 : 3 ≤ |n - m| := hsep n hn m hmA (Ne.symm hmn)
    obtain ⟨htn1, htn2⟩ := ht n hn
    obtain ⟨htm1, htm2⟩ := ht m hmA
    have hlow : (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| ≤ |t n - t m| := by
      rcases le_abs.mp h3 with h | h
      · have hr : (3 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hr : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          push_cast at this
          linarith
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have h3r : (3 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr h3
      rw [Int.cast_abs, Int.cast_sub] at this
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < (2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)| := by linarith
    have hne : |(n : ℝ) - (m : ℝ)| ≠ 0 := (by linarith : (0 : ℝ) < |(n : ℝ) - (m : ℝ)|).ne'
    calc 1 / |t n - t m| ≤ 1 / ((2 / 3 : ℝ) * |(n : ℝ) - (m : ℝ)|) :=
          one_div_le_one_div_of_le hpos hlow
      _ = (3 / 2 : ℝ) / (((n - m).natAbs : ℕ) : ℝ) := by
          rw [hcast m]
          field_simp
  have hbound : ∀ m ∈ A, (n - m).natAbs ≤ ⌊2 * R + 1⌋₊ := by
    intro m hm
    apply Nat.le_floor
    rw [hcast m]
    have h1 := abs_le.mp (hR n hn)
    have h2 := abs_le.mp (hR m hm)
    rw [abs_le]
    constructor <;> linarith
  rw [← sum_filter_add_sum_filter_not (A.erase n) (fun m => m < n) (fun m => 1 / |t n - t m|)]
  have hL : ∑ m ∈ (A.erase n).filter (fun m => m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨_, _⟩, hx2⟩ := hx
      obtain ⟨⟨_, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hU : ∑ m ∈ (A.erase n).filter (fun m => ¬ m < n), 1 / |t n - t m| ≤
      (3 / 2 : ℝ) * (harmonic ⌊2 * R + 1⌋₊ : ℝ) := by
    apply side_le _ _ (fun m => (n - m).natAbs) _ (3 / 2) (by norm_num)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, mem_erase] at hx hy
      obtain ⟨⟨hx1, _⟩, hx2⟩ := hx
      obtain ⟨⟨hy1, _⟩, hy2⟩ := hy
      simp only at hxy
      omega
    · intro m hm
      obtain ⟨⟨hmn, _⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      show 1 ≤ (n - m).natAbs
      omega
    · intro m hm
      obtain ⟨⟨_, hmA⟩, _⟩ := by simpa only [mem_filter, mem_erase] using hm
      exact hbound m hmA
    · intro m hm
      exact key m (mem_filter.mp hm).1
  have hH : (harmonic ⌊2 * R + 1⌋₊ : ℝ) ≤ 1 + Real.log (2 * R + 1) :=
    harmonic_floor_le_one_add_log _ (by linarith)
  linarith
end SepGateF692
end
section
namespace AuditZS
set_option maxHeartbeats 2400000 in
theorem n15 : ArcsZSPlan.Dual := DualProof689.dual
set_option maxHeartbeats 2400000 in
theorem n24 : ArcsZSPlan.Sep := SepGateF692.sep
set_option maxHeartbeats 2400000 in
theorem n25 : ArcsZSPlan.ClassBound := ZsCB684.classBound_of n15 n24
set_option maxHeartbeats 2400000 in
theorem n27 : ArcsZSPlan.S2Arith := S2ArithGateF693.s2arith
set_option maxHeartbeats 2400000 in
theorem n10 : ArcsZS.S2 := ZsS2C684.s2_of n25 n27
end AuditZS
end
section
namespace AuditArcs
set_option maxHeartbeats 2400000 in
theorem s2body : ArcsZS.S2Body := AuditZS.n10 AuditMV.n6
end AuditArcs
end
section
namespace ArcsMSPlan
open ArcsMS Complex Finset
def ScaleBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
          (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ≤
        K * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
def ShortBody : Prop :=
  ∀ δ B C A : ℝ, 0 < δ → 0 < B → 0 < C → 0 < A → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ H : ℝ, x ^ (δ / 2) ≤ H → H ≤ 2 * x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
    ∀ t : ℝ, |t| ≤ x ^ C → ∀ a b : ℝ, H ≤ a → b ≤ 2 * H →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
          (l : ℂ) ^ ((t : ℂ) * I)‖ ≤
        K * H * Real.log x ^ (-A)
def Scale : Prop := MsttBody → ScaleBody
def PartSum : Prop := ScaleBody → ShortBody
def SmoothHarm : Prop :=
  ∀ Z x D : ℝ, 3 ≤ x → D ≤ 2 * x →
    ∑ a ∈ (Icc 1 ⌊Real.sqrt D⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / ((a : ℕ) : ℝ)) ≤ 2 * Real.log x
def Factor : Prop :=
  ∀ (Z : ℝ) (n : ℕ), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * RZ Z n =
    ∑ ak ∈ n.divisorsAntidiagonal,
      (if ∀ p ∈ ak.1.primeFactors, (p : ℝ) ≤ Z then (1 : ℝ) else 0) *
        ((ArithmeticFunction.moebius ak.2 : ℤ) : ℝ)
def Rankin : Prop :=
  ∀ κ δ : ℝ, 0 < κ → κ < 1 → 0 < δ → ∃ C c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ D : ℝ, x ^ δ ≤ D → ∀ N : ℕ,
      ∑ a ∈ (Icc 1 N).filter (fun a : ℕ => Real.sqrt D < (a : ℝ) ∧
          ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ))),
        (1 / ((a : ℕ) : ℝ)) ≤ C * Real.log x * Real.exp (-(c * Real.log x ^ κ))
def Assembly : Prop := ShortBody → SmoothHarm → Factor → Rankin → MellinBody
end ArcsMSPlan
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem sum_antidiagonal_interval (f : ℕ → ℕ → ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2) =
      ∑ u ∈ Icc 1 ⌊b⌋₊, ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, f u k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun v _ => (⟨v.2.1, v.2.2⟩ : Σ _ : ℕ, ℕ))
  · intro v hv
    obtain ⟨hd, hak⟩ := mem_sigma.mp hv
    obtain ⟨hprod, hd0⟩ := Nat.mem_divisorsAntidiagonal.mp hak
    have hu0 : 0 < v.2.1 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hk0 : 0 < v.2.2 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hud : v.2.1 ≤ v.1 := by nlinarith
    have hlow : a ≤ (v.1 : ℝ) := (Nat.ceil_le.mp (mem_Icc.mp hd).1)
    have hhigh : (v.1 : ℝ) ≤ b := (Nat.floor_le hb).trans' (Nat.cast_le.mpr (mem_Icc.mp hd).2)
    have hup : (0 : ℝ) < v.2.1 := Nat.cast_pos.mpr hu0
    have hprodR : (v.2.1 : ℝ) * v.2.2 = (v.1 : ℝ) := by exact_mod_cast hprod
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨hu0, hud.trans (mem_Icc.mp hd).2⟩
    · apply mem_Icc.mpr
      constructor
      · apply Nat.ceil_le.mpr
        exact (div_le_iff₀ hup).mpr (by nlinarith)
      · apply Nat.le_floor
        exact (le_div_iff₀ hup).mpr (by nlinarith)
  · intro v hv w hw heq
    obtain ⟨_, hvp⟩ := mem_sigma.mp hv
    obtain ⟨_, hwp⟩ := mem_sigma.mp hw
    have hvprod := (Nat.mem_divisorsAntidiagonal.mp hvp).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp hwp).1
    have hu : v.2.1 = w.2.1 := congrArg Sigma.fst heq
    have hk : v.2.2 = w.2.2 := by simpa using congrArg Sigma.snd heq
    have hd : v.1 = w.1 := hvprod.symm.trans (by simpa only [hu, hk] using hwprod)
    exact Sigma.ext hd (heq_of_eq (Prod.ext hu hk))
  · intro v hv
    obtain ⟨hu, hk⟩ := mem_sigma.mp hv
    have hu0 : 0 < v.1 := (mem_Icc.mp hu).1
    have huR : (0 : ℝ) < v.1 := Nat.cast_pos.mpr hu0
    have hlow : a ≤ (v.1 : ℝ) * v.2 := by
      have := Nat.ceil_le.mp (mem_Icc.mp hk).1
      simpa only [mul_comm] using (div_le_iff₀ huR).mp this
    have hhigh : (v.1 : ℝ) * v.2 ≤ b := by
      have hfloor := Nat.floor_le (div_nonneg hb huR.le)
      have hk' : (v.2 : ℝ) ≤ b / (v.1 : ℝ) := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hfloor
      simpa only [mul_comm] using (le_div_iff₀ huR).mp hk'
    have hk0 : 0 < v.2 := by
      have hprodpos : (0 : ℝ) < (v.1 : ℝ) * v.2 := ha.trans_le hlow
      by_contra hknot
      have hz : v.2 = 0 := Nat.eq_zero_of_not_pos hknot
      simpa only [hz, Nat.cast_zero, mul_zero, lt_self_iff_false] using hprodpos
    refine ⟨⟨v.1 * v.2, (v.1, v.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      constructor
      · exact Nat.ceil_le.mpr (by exact_mod_cast hlow)
      · exact Nat.le_floor (by exact_mod_cast hhigh)
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hu0.ne' hk0.ne'⟩
  · intro v hv
    rfl
set_option maxHeartbeats 2400000 in
theorem factor_interval (hfactor : ArcsMSPlan.Factor) (Z a b t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)) =
      ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z),
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) *
          ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  let f : ℕ → ℕ → ℂ := fun u k =>
    (if ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) * (χ k * (k : ℂ) ^ ((t : ℂ) * I))
  have hterm : ∀ d, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I) =
      ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2 := by
    intro d
    have h := congrArg Complex.ofReal (hfactor Z d)
    push_cast at h
    rw [h, sum_mul, sum_mul]
    apply sum_congr rfl
    intro ak hak
    have hd := (Nat.mem_divisorsAntidiagonal.mp hak).1
    rw [← hd, Nat.cast_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    dsimp [f]
    split_ifs <;> norm_num <;> ring
  simp_rw [hterm]
  rw [sum_antidiagonal_interval f a b ha hb, sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases hsm : ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z
  · dsimp only [f]
    rw [if_pos hsm]
    simp only [if_pos hsm, one_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  · dsimp only [f]
    rw [if_neg hsm]
    simp only [if_neg hsm, zero_mul, sum_const_zero]
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem norm_mobius_twist_le_one (q k : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hpow : ‖(k : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hkpos ((t : ℂ) * I)
    simpa using h
  rcases ArithmeticFunction.moebius_eq_or k with h | h | h
  · simp [h]
  · simpa only [h, Int.cast_one, one_mul, norm_mul, hpow, mul_one] using χ.norm_le_one k
  · simpa only [h, Int.cast_neg, Int.cast_one, neg_one_mul, norm_mul, norm_neg, hpow,
      mul_one] using χ.norm_le_one k
set_option maxHeartbeats 2400000 in
theorem norm_outer_twist_le_one (q u : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hu : 0 < u) : ‖χ u * (u : ℂ) ^ ((t : ℂ) * I)‖ ≤ 1 := by
  have hpow : ‖(u : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hu) ((t : ℂ) * I)
  simpa only [norm_mul, hpow, mul_one] using χ.norm_le_one u
set_option maxHeartbeats 2400000 in
theorem trivial_inner (D a b : ℝ) (hD : 0 < D) (ha : 0 < a) (hb : b ≤ 2 * D)
    (u q : ℕ) (hu : 0 < u) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ ≤
      2 * D / (u : ℝ) := by
  have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hsub : Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊ ⊆ Icc 1 ⌊2 * D / (u : ℝ)⌋₊ := by
    intro k hk
    apply mem_Icc.mpr
    constructor
    · exact (Nat.ceil_pos.mpr (div_pos ha huR)).trans_le (mem_Icc.mp hk).1
    · exact (mem_Icc.mp hk).2.trans
        (Nat.floor_mono (div_le_div_of_nonneg_right hb huR.le))
  calc
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
        ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, (1 : ℝ) :=
      sum_le_sum (fun k _ => norm_mobius_twist_le_one q k χ t)
    _ = ((Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊2 * D / (u : ℝ)⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (⌊2 * D / (u : ℝ)⌋₊ : ℝ) := by simp
    _ ≤ 2 * D / (u : ℝ) := Nat.floor_le (by positivity)
end MellinWork721
end
section
namespace MellinWork721
open Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 2400000 in
theorem eventual_rankin_decay (κ c A F : ℝ) (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      F * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) := by
  let G := max F 0 + 1
  have hG : 0 < G := by dsimp [G]; positivity
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc (-(A + 1) / κ)).comp_tendsto
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)
  have hbound := hsmall.bound (one_div_pos.mpr hG)
  filter_upwards [hbound, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x hx hlog
  have heq : (Real.log x ^ κ) ^ (-(A + 1) / κ) = Real.log x ^ (-(A + 1)) := by
    rw [← Real.rpow_mul hlog.le]
    congr 1
    field_simp
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos hlog κ) _)] at hx
  rw [heq] at hx
  have hF : F ≤ G := by dsimp [G]; linarith [le_max_left F 0]
  calc
    _ ≤ G * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hlog.le)
        (Real.exp_pos _).le
    _ ≤ G * Real.log x * ((1 / G) * Real.log x ^ (-(A + 1))) := by
      exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hx) (by positivity)
    _ = Real.log x * Real.log x ^ (-(A + 1)) := by field_simp
    _ = Real.log x ^ (-A) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlog]
      congr 1
      ring
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex Filter
set_option maxHeartbeats 2400000 in
theorem assembly : ArcsMSPlan.Assembly := by
  classical
  intro hshort hharm hfactor hrankin δ B C κ A hδ hB hC hκ hκ1 hA
  obtain ⟨K, xs, hs⟩ := hshort δ B C (A + 1) hδ hB hC (by linarith)
  obtain ⟨J, c, xr, hc, hr⟩ := hrankin κ δ hκ hκ1 hδ
  let P := max K 0
  let Q := max J 0
  have hP : 0 ≤ P := le_max_right _ _
  have hQ : 0 ≤ Q := le_max_right _ _
  obtain ⟨xe, he⟩ := eventually_atTop.mp (eventual_rankin_decay κ c A (2 * Q) hκ hc)
  refine ⟨2 * P + 1, max xs (max xr (max xe 3)), ?_⟩
  intro x hx D hDlo hDhi a b ha hb q χ hq hqB t ht
  have hx3 : 3 ≤ x := (le_max_right xe 3).trans
    ((le_max_right xr (max xe 3)).trans ((le_max_right xs _).trans hx))
  have hxpos : 0 < x := by linarith
  have hD : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hDlo
  have hapos : 0 < a := hD.trans_le ha
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsave : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlog.le _
  have hfinal : 0 ≤ (2 * P + 1) * D * Real.log x ^ (-A) := by positivity
  by_cases hb0 : 0 ≤ b
  swap
  · have hceil : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr hapos
    rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt hceil, sum_empty, norm_zero]
    exact hfinal
  let Z := Real.exp (Real.log x ^ (1 - κ))
  let U : Finset ℕ := (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z)
  let S : Finset ℕ := U.filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt D)
  let T : Finset ℕ := U.filter (fun u : ℕ => ¬ (u : ℝ) ≤ Real.sqrt D)
  let inner : ℕ → ℂ := fun u =>
    ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)
  have hupos : ∀ u ∈ U, 0 < u := fun u hu => (mem_Icc.mp (mem_filter.mp hu).1).1
  have hsmall : ∀ u ∈ S, ‖inner u‖ ≤ P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ)) := by
    intro u hu
    obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
    have hu0 : 0 < u := hupos u huU
    have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu0
    have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu0
    have hlow : x ^ (δ / 2) ≤ D / (u : ℝ) := by
      have hsqrtlo : x ^ (δ / 2) ≤ Real.sqrt D := by
        calc
          _ = Real.sqrt (x ^ δ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
            congr 1
            ring
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hDlo
      apply hsqrtlo.trans
      apply (le_div_iff₀ huR).mpr
      nlinarith [Real.sq_sqrt hD.le, mul_nonneg (Real.sqrt_nonneg D) (sub_nonneg.mpr husqrt)]
    have hhigh : D / (u : ℝ) ≤ 2 * x := by
      apply le_trans _ hDhi
      apply (div_le_iff₀ huR).mpr
      nlinarith
    have h' := hs x ((le_max_left xs _).trans hx) (D / (u : ℝ)) hlow hhigh q χ hq hqB t ht
      (a / (u : ℝ)) (b / (u : ℝ)) (div_le_div_of_nonneg_right ha huR.le) (by
        have := div_le_div_of_nonneg_right hb huR.le
        convert! this using 1 <;> ring)
    calc
      _ ≤ K * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) := h'
      _ ≤ P * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left K 0) (div_nonneg hD.le huR.le)) hsave
      _ = _ := by ring
  have hlarge : ∀ u ∈ T, ‖inner u‖ ≤ 2 * D * (1 / (u : ℝ)) := by
    intro u hu
    have hu0 := hupos u (mem_filter.mp hu).1
    have h' := trivial_inner D a b hD hapos hb u q hu0 χ t
    simpa only [inner, div_eq_mul_inv, one_mul] using h'
  have hSharm : ∑ u ∈ S, (1 / (u : ℝ)) ≤ 2 * Real.log x := by
    have hsub : S ⊆ (Icc 1 ⌊Real.sqrt D⌋₊).filter
        (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hubase).1, Nat.le_floor husqrt⟩, husmooth⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans (hharm Z x D hx3 hDhi)
  have hTrankin : ∑ u ∈ T, (1 / (u : ℝ)) ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
    have hsub : T ⊆ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
        ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, hunot⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨hubase, lt_of_not_ge hunot, husmooth⟩
    have h' := hr x ((le_max_left xr _).trans ((le_max_right xs _).trans hx)) D hDlo ⌊b⌋₊
    calc
      _ ≤ ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
          ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z), (1 / (u : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ J * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := h'
      _ ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left J 0) hlog.le)
          (Real.exp_pos _).le
  have hdec : 2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) :=
    he x ((le_max_left xe 3).trans
      ((le_max_right xr _).trans ((le_max_right xs _).trans hx)))
  have hlogcancel : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  rw [factor_interval hfactor Z a b t hapos hb0 q χ]
  calc
    _ ≤ ∑ u ∈ U, ‖(χ u * (u : ℂ) ^ ((t : ℂ) * I)) * inner u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ U, ‖inner u‖ := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_outer_twist_le_one q u χ t (hupos u hu)) (norm_nonneg (inner u))
    _ = (∑ u ∈ S, ‖inner u‖) + ∑ u ∈ T, ‖inner u‖ :=
      (sum_filter_add_sum_filter_not U (fun u => (u : ℝ) ≤ Real.sqrt D) _).symm
    _ ≤ (∑ u ∈ S, P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ))) +
        ∑ u ∈ T, 2 * D * (1 / (u : ℝ)) :=
      add_le_add (sum_le_sum hsmall) (sum_le_sum hlarge)
    _ = P * D * Real.log x ^ (-(A + 1)) * (∑ u ∈ S, (1 / (u : ℝ))) +
        2 * D * (∑ u ∈ T, (1 / (u : ℝ))) := by rw [mul_sum, mul_sum]
    _ ≤ P * D * Real.log x ^ (-(A + 1)) * (2 * Real.log x) +
        2 * D * (Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hSharm (by positivity))
        (mul_le_mul_of_nonneg_left hTrankin (by positivity))
    _ = 2 * P * D * Real.log x ^ (-A) +
        D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by
      calc
        _ = 2 * P * D * (Real.log x ^ (-(A + 1)) * Real.log x) +
            D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by ring
        _ = _ := by rw [hlogcancel]
    _ ≤ 2 * P * D * Real.log x ^ (-A) + D * Real.log x ^ (-A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hD.le)
    _ = (2 * P + 1) * D * Real.log x ^ (-A) := by ring
end MellinWork721
end
section
namespace MellinWork721
open Finset ArithmeticFunction
open scoped Classical
noncomputable def primeCut (P : ℕ → Prop) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if n = 0 then 0 else if ∀ p ∈ n.primeFactors, P p then 1 else 0, by simp⟩
set_option maxHeartbeats 2400000 in
theorem primeCut_apply (P : ℕ → Prop) (n : ℕ) (hn : n ≠ 0) :
    primeCut P n = if ∀ p ∈ n.primeFactors, P p then 1 else 0 := by
  classical
  simp [primeCut, hn]
set_option maxHeartbeats 2400000 in
theorem primeCut_one (P : ℕ → Prop) : primeCut P 1 = 1 := by
  classical
  rw [primeCut_apply P 1 one_ne_zero]
  simp
set_option maxHeartbeats 2400000 in
theorem primeCut_mult (P : ℕ → Prop) : (primeCut P).IsMultiplicative := by
  classical
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨primeCut_one P, ?_⟩
  intro m n hm hn _
  simp only [primeCut_apply P _ (mul_ne_zero hm hn), primeCut_apply P m hm,
    primeCut_apply P n hn, Nat.primeFactors_mul hm hn, forall_mem_union]
  split_ifs <;> simp_all
set_option maxHeartbeats 2400000 in
theorem primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    primeCut P (p ^ (k + 1)) = if P p then 1 else 0 := by
  classical
  rw [primeCut_apply P _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_pow_succ,
    hp.primeFactors]
  simp
set_option maxHeartbeats 2400000 in
theorem mu_primeCut_prime_pow (P : ℕ → Prop) (p k : ℕ) (hp : p.Prime) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * primeCut P) (p ^ (k + 1)) =
      primeCut P (p ^ (k + 1)) - primeCut P (p ^ k) := by
  classical
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b =>
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a * primeCut P b),
    Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ', sum_range_succ']
  have htail : ∑ i ∈ range k,
      ((ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℤ) : ℝ) *
        primeCut P (p ^ (k + 1) / p ^ (i + 1 + 1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : i + 1 + 1 ≠ 0)]
    simp
  simp only [Nat.zero_add, pow_zero, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, one_mul, Nat.div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_neg, neg_mul, Int.cast_one]
  rw [htail]
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_left _ hp.pos]
  rw [hdiv]
  ring
set_option maxHeartbeats 2400000 in
theorem factor : ArcsMSPlan.Factor := by
  classical
  intro Z n
  let rough := primeCut (fun p => Z < (p : ℝ))
  let smooth := primeCut (fun p => (p : ℝ) ≤ Z)
  let μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  have hmul : ArithmeticFunction.pmul μ rough = μ * smooth := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (primeCut_mult _)) _
      (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (primeCut_mult _))).mpr
    intro p k hp
    cases k with
    | zero => simp [ArithmeticFunction.pmul_apply, primeCut_one, rough, smooth, μ]
    | succ k =>
      rw [mu_primeCut_prime_pow _ _ _ hp]
      simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply]
      change ((ArithmeticFunction.moebius (p ^ (k + 1)) : ℤ) : ℝ) *
        primeCut (fun p => Z < (p : ℝ)) (p ^ (k + 1)) =
        primeCut (fun p => (p : ℝ) ≤ Z) (p ^ (k + 1)) -
          primeCut (fun p => (p : ℝ) ≤ Z) (p ^ k)
      rw [primeCut_prime_pow _ _ _ hp, primeCut_prime_pow _ _ _ hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k + 1 ≠ 0)]
      cases k with
      | zero =>
        simp only [zero_add, pow_zero, primeCut_one, ite_true]
        by_cases hZ : (p : ℝ) ≤ Z
        · simp [hZ, not_lt.mpr hZ]
        · simp [hZ, lt_of_not_ge hZ]
      | succ k =>
        rw [primeCut_prime_pow _ _ _ hp]
        have hk : k + 1 + 1 ≠ 1 := by omega
        simp [hk]
  by_cases hn : n = 0
  · subst n
    simp
  have hrough : rough n = ArcsMS.RZ Z n := by
    simp [rough, primeCut_apply _ _ hn, ArcsMS.RZ]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hmul
  rw [ArithmeticFunction.pmul_apply, hrough, mul_comm μ smooth,
    ArithmeticFunction.mul_apply] at h
  change ((ArithmeticFunction.moebius n : ℤ) : ℝ) * ArcsMS.RZ Z n = _ at h
  rw [h]
  apply sum_congr rfl
  intro ak hak
  have ha0 : ak.1 ≠ 0 := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hak).1
    intro heq
    rw [heq, zero_mul] at hprod
    exact hn hprod.symm
  simp [smooth, μ, primeCut_apply _ _ ha0]
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
theorem smoothHarm : ArcsMSPlan.SmoothHarm := by
  intro Z x D hx hD
  have hxpos : 0 < x := by linarith
  have hxnonneg : 0 ≤ x := hxpos.le
  have hlog1 : 1 ≤ Real.log x := by
    have hxe : Real.exp 1 ≤ x := (Real.exp_one_lt_three.le).trans hx
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hDx : D ≤ x ^ 2 := hD.trans (by nlinarith)
  have hsqrt : Real.sqrt D ≤ x := by
    calc
      Real.sqrt D ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hDx
      _ = x := Real.sqrt_sq hxnonneg
  let n : ℕ := ⌊Real.sqrt D⌋₊
  have hnx : (n : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg D)).trans hsqrt
  have hsub : ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z),
      (1 / (a : ℝ)) ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro a _ _
    positivity
  have heq : (∑ a ∈ Icc 1 n, (1 / (a : ℝ))) = (harmonic n : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  by_cases hn : n = 0
  · simpa [n, hn] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ Real.log x))
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      _ ≤ ∑ a ∈ Icc 1 n, (1 / (a : ℝ)) := hsub
      _ = (harmonic n : ℝ) := heq
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
      _ ≤ 1 + Real.log x := add_le_add le_rfl (Real.log_le_log hnpos hnx)
      _ ≤ 2 * Real.log x := by linarith
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem norm_sum_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k ≤ n, ‖∑ i ∈ range k, c i‖ ≤ M) :
    ‖∑ i ∈ range n, w i • c i‖ ≤ 2 * M * w (n - 1) := by
  cases n with
  | zero => simpa using mul_nonneg (mul_nonneg (by norm_num) hM) (hw 0)
  | succ n =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hstep : ∀ i, 0 ≤ w (i + 1) - w i :=
      fun i => sub_nonneg.mpr (hmono (Nat.le_succ i))
    calc
      ‖w n • (∑ i ∈ range (n + 1), c i) -
          ∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖
        ≤ ‖w n • (∑ i ∈ range (n + 1), c i)‖ +
            ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), c j‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ w n * M + ∑ i ∈ range n, (w (i + 1) - w i) * M := by
          apply add_le_add
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
            exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (hw n)
          · apply sum_le_sum
            intro i hi
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hstep i)]
            exact mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
              have := mem_range.mp hi
              omega)) (hstep i)
      _ = w n * M + (w n - w 0) * M := by
          rw [← sum_mul, sum_range_sub]
      _ ≤ 2 * M * w n := by nlinarith [mul_nonneg (hw 0) hM]
set_option maxHeartbeats 2400000 in
theorem norm_sum_Icc_smul_le (w : ℕ → ℝ) (c : ℕ → ℂ) (m n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) (hmono : Monotone w)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, w i • c i‖ ≤ 2 * M * w n := by
  by_cases hmn : m ≤ n
  · have hset : ∀ k, Icc m k = Ico m (k + 1) := by
      intro k
      ext i
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hset n, sum_Ico_eq_sum_range]
    have hp : ∀ k ≤ n + 1 - m, ‖∑ i ∈ range k, c (m + i)‖ ≤ M := by
      intro k hk
      cases k with
      | zero => simpa using hM
      | succ k =>
        have hk' : m + k ≤ n := by omega
        have heq : ∑ i ∈ range (k + 1), c (m + i) = ∑ i ∈ Icc m (m + k), c i := by
          rw [hset, sum_Ico_eq_sum_range]
          have hlen : m + k + 1 - m = k + 1 := by omega
          rw [hlen]
        rw [heq]
        exact hprefix (m + k) (by omega) hk'
    have h := norm_sum_smul_le (fun i => w (m + i)) (fun i => c (m + i))
      (n + 1 - m) M hM (fun i => hw (m + i))
      (fun i j hij => hmono (Nat.add_le_add_left hij m)) hp
    have hind : m + (n + 1 - m - 1) = n := by omega
    simpa only [hind] using h
  · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hmn), sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM) (hw n)
set_option maxHeartbeats 2400000 in
theorem norm_sum_Icc_sqrt_mul_le (c : ℕ → ℂ) (m n : ℕ) (M H : ℝ)
    (hM : 0 ≤ M) (hn : (n : ℝ) ≤ 2 * H)
    (hprefix : ∀ k, m ≤ k → k ≤ n → ‖∑ i ∈ Icc m k, c i‖ ≤ M) :
    ‖∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i‖ ≤ 2 * M * Real.sqrt (2 * H) := by
  have heq : ∑ i ∈ Icc m n, (Real.sqrt i : ℂ) * c i =
      ∑ i ∈ Icc m n, Real.sqrt i • c i := by simp only [Complex.real_smul]
  rw [heq]
  exact (norm_sum_Icc_smul_le (fun i => Real.sqrt i) c m n M hM
    (fun i => Real.sqrt_nonneg i)
    (fun i j hij => Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) hprefix).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
        (mul_nonneg (by norm_num) hM))
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem sqrt_mul_mstt_term (l : ℕ) (hl : 0 < l) (z : ℂ) (t : ℝ) :
    (Real.sqrt l : ℂ) * (z / (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) =
      z * (l : ℂ) ^ ((t : ℂ) * I) := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [hs]
  simp only [div_eq_mul_inv]
  rw [← Complex.cpow_neg]
  calc
    (l : ℂ) ^ (1 / 2 : ℂ) *
        (z * (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) =
        z * ((l : ℂ) ^ (1 / 2 : ℂ) *
          (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) := by ring
    _ = z * (l : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hl0]
      congr 2
      push_cast
      ring
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem partSum : ArcsMSPlan.PartSum := by
  intro hscale δ B C A hδ hB hC hA
  obtain ⟨K, x0, h⟩ := hscale δ B C A hδ hB hC hA
  refine ⟨2 * Real.sqrt 2 * max K 0, max x0 2, ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hx2 : 2 ≤ x := (le_max_right x0 2).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hH : 0 < H := (Real.rpow_pos_of_pos hxpos (δ / 2)).trans_le hHlo
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let M := max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : (⌊b⌋₊ : ℝ) ≤ 2 * H := by
    by_cases hb0 : 0 ≤ b
    · exact (Nat.floor_le hb0).trans hb
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb0)]
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hH).le
  let c : ℕ → ℂ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
    (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
  have hp : ∀ k, ⌈a⌉₊ ≤ k → k ≤ ⌊b⌋₊ → ‖∑ l ∈ Icc ⌈a⌉₊ k, c l‖ ≤ M := by
    intro k hmk hkn
    have hkbound : (k : ℝ) ≤ 2 * H := (Nat.cast_le.mpr hkn).trans hn
    have h' := h x ((le_max_left x0 2).trans hx) H hHlo hHhi q χ hq hqB t ht a
      (k : ℝ) ha hkbound
    simp only [Nat.floor_natCast] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (Real.rpow_nonneg hH.le _)) (Real.rpow_nonneg hlog _))
  have habel := norm_sum_Icc_sqrt_mul_le c ⌈a⌉₊ ⌊b⌋₊ M H hM hn hp
  have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, (Real.sqrt l : ℂ) * c l) =
      ∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
        (l : ℂ) ^ ((t : ℂ) * I) := by
    apply sum_congr rfl
    intro l hl
    apply sqrt_mul_mstt_term
    exact lt_of_lt_of_le (Nat.ceil_pos.mpr (hH.trans_le ha)) (mem_Icc.mp hl).1
  rw [heq] at habel
  calc
    _ ≤ 2 * M * Real.sqrt (2 * H) := habel
    _ = (2 * Real.sqrt 2 * max K 0) * H * Real.log x ^ (-A) := by
      dsimp [M]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (2 * Real.sqrt 2 * max K 0) * (Real.sqrt H) ^ 2 * Real.log x ^ (-A) := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
lemma factorial_exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith
set_option maxHeartbeats 2400000 in
lemma factorial_log_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp
set_option maxHeartbeats 2400000 in
theorem prime_log_sum_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤ Real.log n + Real.log 4 := by
  have hlow : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) -
      Chebyshev.theta n ≤ Real.log (n.factorial : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, factorial_log_primes, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have h := mul_le_mul_of_nonneg_right (factorial_exponent_lower n p hp') hlog
    convert! h using 1 <;> ring
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupper : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left hupper hpos
set_option maxHeartbeats 2400000 in
theorem prime_log_sum_exp_le (lam : ℝ) (hlam : 1 ≤ lam) :
    (∑ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊, Real.log (p : ℝ) / p) ≤ 4 * lam := by
  have hexp : 1 ≤ Real.exp lam := Real.one_le_exp_iff.mpr (by linarith)
  have hn : 1 ≤ ⌊Real.exp lam⌋₊ := Nat.le_floor (by simpa using hexp)
  have hnpos : (0 : ℝ) < ⌊Real.exp lam⌋₊ := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (⌊Real.exp lam⌋₊ : ℝ) ≤ lam := by
    simpa only [Real.log_exp] using Real.log_le_log hnpos (Nat.floor_le (Real.exp_pos lam).le)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  exact (prime_log_sum_nat_le _ hn).trans (by linarith)
end MellinWork721
end
section
namespace MellinWork721
set_option maxHeartbeats 2400000 in
lemma exp_one_sixteenth_le : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
  have h := Real.add_one_le_exp (-1 / 16 : ℝ)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 16 : ℝ)).le
  rw [← Real.exp_add] at h'
  norm_num at h'
  linarith
set_option maxHeartbeats 2400000 in
theorem euler_factor_compare (lam : ℝ) (hlam : 1 ≤ lam) (p : ℕ) (hp : p.Prime)
    (hpl : Real.log (p : ℝ) ≤ lam) :
    (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ ≤
      (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
  let alpha : ℝ := 1 / (16 * lam)
  let beta : ℝ := 1 / lam
  let a : ℝ := (p : ℝ) ^ (-1 + alpha)
  let b : ℝ := (p : ℝ) ^ (-1 - beta)
  let d : ℝ := (alpha + beta) * Real.log (p : ℝ)
  have hlampos : 0 < lam := by linarith
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpa : (p : ℝ) ^ alpha ≤ 16 / 15 := by
    rw [Real.rpow_def_of_pos hpR]
    apply le_trans _ exp_one_sixteenth_le
    apply Real.exp_le_exp.mpr
    calc
      Real.log (p : ℝ) * alpha ≤ lam * alpha := mul_le_mul_of_nonneg_right hpl halpha.le
      _ = 1 / 16 := by dsimp [alpha]; field_simp
  have haid : a = (p : ℝ) ^ alpha / p := by
    dsimp [a]
    rw [show -1 + alpha = alpha - 1 by ring, Real.rpow_sub hpR, Real.rpow_one]
  have ha : a ≤ (16 / 15 : ℝ) / p := by
    rw [haid]
    exact div_le_div_of_nonneg_right hpa hpR.le
  have ha8 : a ≤ 8 / 15 := ha.trans ((div_le_iff₀ hpR).mpr (by nlinarith))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hpR.le _
  have hba : b ≤ a := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hda : 0 < 1 - a := by linarith
  have hdb : 0 < 1 - b := by linarith
  have hbid : b = a * Real.exp (-d) := by
    dsimp [b, a, d]
    rw [Real.rpow_def_of_pos hpR, Real.rpow_def_of_pos hpR, ← Real.exp_add]
    congr 1
    ring
  have hab : a - b ≤ a * d := by
    have h := Real.add_one_le_exp (-d)
    have h' := mul_le_mul_of_nonneg_left h ha0
    rw [← hbid] at h'
    nlinarith
  have hv : (a - b) / (1 - a) ≤ (16 / 7 : ℝ) * d / p := by
    apply (div_le_iff₀ hda).mpr
    calc
      a - b ≤ a * d := hab
      _ ≤ ((16 / 15 : ℝ) / p) * d := mul_le_mul_of_nonneg_right ha hd
      _ = ((16 / 7 : ℝ) * d / p) * (7 / 15) := by ring
      _ ≤ ((16 / 7 : ℝ) * d / p) * (1 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv' : (a - b) / (1 - a) ≤ (17 / (7 * lam)) * (Real.log (p : ℝ) / p) := by
    convert! hv using 1
    dsimp [d, alpha, beta]
    field_simp
    ring
  have hratio : (1 - b) / (1 - a) ≤
      Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p)) := by
    calc
      _ = (a - b) / (1 - a) + 1 := by field_simp; ring
      _ ≤ Real.exp ((a - b) / (1 - a)) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr hv'
  change (1 - a)⁻¹ ≤ (1 - b)⁻¹ * _
  calc
    _ = (1 - b)⁻¹ * ((1 - b) / (1 - a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hdb.le)
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
theorem rankin_of_smooth_moment (M : ℝ)
    (hmoment : ∀ (lam : ℝ), 1 ≤ lam → ∀ N : ℕ,
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam),
        (n : ℝ) ^ (-1 + 1 / (16 * lam)) ≤ M * lam) : ArcsMSPlan.Rankin := by
  classical
  have hM1 : 1 ≤ M := by
    have h := hmoment 1 le_rfl 1
    have hP : ∀ p ∈ (1 : ℕ).primeFactors, (p : ℝ) ≤ Real.exp 1 := by simp
    rw [Icc_self, filter_singleton, if_pos hP, sum_singleton] at h
    simpa using h
  have hM : 0 ≤ M := zero_le_one.trans hM1
  intro κ δ hκ hκ1 hδ
  refine ⟨M, δ / 32, Real.exp 1, by positivity, ?_⟩
  intro x hx D hD N
  let L := Real.log x
  let lam := L ^ (1 - κ)
  let α := 1 / (16 * lam)
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hL1 : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL : 0 < L := by linarith
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hL1 (by linarith)
  have hlam : 0 < lam := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hDpos : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hD
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hlamL : lam ≤ L := by
    calc
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one L
  have hprod : lam * L ^ κ = L := by
    dsimp [lam]
    rw [← Real.rpow_add hL]
    have heq : (1 - κ) + κ = 1 := by ring
    rw [heq, Real.rpow_one]
  have hratio : L / lam = L ^ κ := (div_eq_iff hlam.ne').mpr (by nlinarith [hprod])
  have hlogD : δ * L ≤ Real.log D := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos δ) hD
    simpa only [Real.log_rpow hxpos] using h
  have hlogT : δ * L / 2 ≤ Real.log (Real.sqrt D) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hDpos]
    linarith
  have hTbound : (Real.sqrt D) ^ (-α) ≤ Real.exp (-(δ / 32 * L ^ κ)) := by
    rw [Real.rpow_def_of_pos hsqrt]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (δ * L / 2) * (-α) := mul_le_mul_of_nonpos_right hlogT (by linarith)
      _ = -(δ / 32 * (L / lam)) := by dsimp [α]; field_simp; ring
      _ = _ := by rw [hratio]
  let S : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    Real.sqrt D < (n : ℝ) ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  let T : Finset ℕ := (Icc 1 N).filter (fun n : ℕ =>
    ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.exp lam)
  have hsub : S ⊆ T := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
  have hterm : ∀ n ∈ S, 1 / (n : ℝ) ≤ (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
    intro n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
    have hTn : Real.sqrt D ≤ (n : ℝ) := (mem_filter.mp hn).2.1.le
    have hneg : (n : ℝ) ^ (-α) ≤ (Real.sqrt D) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hsqrt hTn (by linarith)
    calc
      _ = (n : ℝ) ^ (-α) * (n : ℝ) ^ (-1 + α) := by
        rw [← Real.rpow_add hnp]
        have heq : -α + (-1 + α) = (-1 : ℝ) := by ring
        rw [heq, Real.rpow_neg_one]
        exact one_div _
      _ ≤ _ := mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hnp.le _)
  calc
    _ ≤ ∑ n ∈ S, (Real.sqrt D) ^ (-α) * (n : ℝ) ^ (-1 + α) := sum_le_sum hterm
    _ = (Real.sqrt D) ^ (-α) * (∑ n ∈ S, (n : ℝ) ^ (-1 + α)) := (mul_sum ..).symm
    _ ≤ (Real.sqrt D) ^ (-α) * (∑ n ∈ T, (n : ℝ) ^ (-1 + α)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (Real.rpow_nonneg hsqrt.le _)
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * lam) :=
      mul_le_mul hTbound (hmoment lam hlam1 N)
        (sum_nonneg (by intros; positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp (-(δ / 32 * L ^ κ)) * (M * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlamL hM) (Real.exp_pos _).le
    _ = M * Real.log x * Real.exp (-(δ / 32 * Real.log x ^ κ)) := by dsimp [L]; ring
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
theorem smooth_moment_le_product (Y s : ℝ) (hs : s < 0) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y), (n : ℝ) ^ s) ≤
      ∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ s)⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by
        intro m n
        exact (by rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]) }
  let P : Finset ℕ := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hs
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := by
    exact hasSum_subtype_iff_indicator.mp H
  let U : Finset ℕ := (Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Y)
  have hU : ∀ n ∈ U, n ∈ Nat.factoredNumbers P := by
    intro n hn
    obtain ⟨hnbase, hnsmooth⟩ := mem_filter.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (Nat.ne_of_gt (mem_Icc.mp hnbase).1)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hnsmooth p hp), Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ n ∈ U, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n := by
      apply sum_congr rfl
      intro n hn
      rw [Set.indicator_of_mem (hU n hn)]
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹ := by
      apply sum_le_hasSum U _ Hnat
      intro n hn
      by_cases hnP : n ∈ Nat.factoredNumbers P
      · rw [Set.indicator_of_mem hnP]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) s
      · rw [Set.indicator_of_notMem hnP]
set_option maxHeartbeats 2400000 in
theorem rankin_of_euler_bound (M : ℝ)
    (hEuler : ∀ lam : ℝ, 1 ≤ lam →
      (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
        (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤ M * lam) : ArcsMSPlan.Rankin := by
  apply rankin_of_smooth_moment M
  intro lam hlam N
  have hden : 0 < 16 * lam := by linarith
  have hfrac : 1 / (16 * lam) < 1 := (div_lt_one hden).mpr (by linarith)
  exact (smooth_moment_le_product (Real.exp lam) (-1 + 1 / (16 * lam))
    (by linarith) N).trans (hEuler lam hlam)
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
theorem tsum_negative_rpow_le (beta : ℝ) (hbeta : 0 < beta) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - beta)) ≤ 1 + 1 / beta := by
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  have hanti : AntitoneOn (fun r : ℝ => r ^ s) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by linarith)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun r : ℝ => r ^ s) 1
    (by simpa only [Nat.cast_one] using hanti)
    (by simpa only [Nat.cast_one] using
      integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1))
    (by intro t ht; apply Real.rpow_nonneg; have := Set.mem_Ioi.mp ht; norm_num at this; linarith)
  simp only [Nat.cast_one] at ht
  rw [integral_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ) < 1)] at ht
  have hval : -(1 : ℝ) ^ (s + 1) / (s + 1) = 1 / beta := by
    rw [Real.one_rpow]
    have heq : s + 1 = -beta := by dsimp [s]; ring
    rw [heq]
    simp
  rw [hval] at ht
  have hfull := Real.summable_nat_rpow.mpr hs
  have hsplit := hfull.sum_add_tsum_nat_add 2
  calc
    _ = 1 + ∑' n : ℕ, (n + 2 : ℝ) ^ s := by
      rw [← hsplit]
      norm_num [sum_range_succ, Real.zero_rpow (by linarith : s ≠ 0), Nat.cast_add]
    _ ≤ 1 + 1 / beta := add_le_add le_rfl (by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using ht)
set_option maxHeartbeats 2400000 in
theorem regular_euler_product_le (Y beta : ℝ) (hbeta : 0 < beta) :
    (∏ p ∈ Nat.primesLE ⌊Y⌋₊, (1 - (p : ℝ) ^ (-1 - beta))⁻¹) ≤ 1 + 1 / beta := by
  classical
  let s : ℝ := -1 - beta
  have hs : s < -1 := by dsimp [s]; linarith
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro m n; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  let P := Nat.primesLE ⌊Y⌋₊
  have hgeo : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ s‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hgeo P).2
  have hPfilter : P.filter Nat.Prime = P := filter_eq_self.mpr
    (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [hPfilter] at H
  have Hnat : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s))
      (∏ p ∈ P, (1 - (p : ℝ) ^ s)⁻¹) := hasSum_subtype_iff_indicator.mp H
  have hcomp : ∀ n : ℕ, (Nat.factoredNumbers P).indicator (fun n : ℕ => (n : ℝ) ^ s) n ≤ (n : ℝ) ^ s := by
    intro n
    by_cases hn : n ∈ Nat.factoredNumbers P
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) s
  calc
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s :=
      hasSum_le hcomp Hnat (Real.summable_nat_rpow.mpr hs).hasSum
    _ ≤ 1 + 1 / beta := tsum_negative_rpow_le beta hbeta
end MellinWork721
end
section
namespace MellinWork721
open Finset
set_option maxHeartbeats 2400000 in
theorem shifted_euler_product_bound (lam : ℝ) (hlam : 1 ≤ lam) :
    (∏ p ∈ Nat.primesLE ⌊Real.exp lam⌋₊,
      (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹) ≤
      (2 * Real.exp (68 / 7 : ℝ)) * lam := by
  classical
  have hlampos : 0 < lam := by linarith
  have hbeta : 0 < 1 / lam := by positivity
  let P := Nat.primesLE ⌊Real.exp lam⌋₊
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hplog : ∀ p ∈ P, Real.log (p : ℝ) ≤ lam := by
    intro p hp
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (hprime p hp).pos
    have hpexp : (p : ℝ) ≤ Real.exp lam :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (Real.exp_pos lam).le)
    simpa only [Real.log_exp] using Real.log_le_log hpR hpexp
  have hpowneg : -1 + 1 / (16 * lam) < 0 := by
    have h : 1 / (16 * lam) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hfirst : ∀ p ∈ P, 0 ≤ (1 - (p : ℝ) ^ (-1 + 1 / (16 * lam)))⁻¹ := by
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt) hpowneg
    linarith
  have hregular : 0 ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ := by
    apply prod_nonneg
    intro p hp
    apply inv_nonneg.mpr
    have h := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < p by exact_mod_cast (hprime p hp).one_lt)
      (show -1 - 1 / lam < 0 by linarith)
    linarith
  have hsum : (17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ 68 / 7 := by
    have h := mul_le_mul_of_nonneg_left (prime_log_sum_exp_le lam hlam)
      (by positivity : 0 ≤ 17 / (7 * lam))
    have heq : (17 / (7 * lam)) * (4 * lam) = (68 / 7 : ℝ) := by field_simp; norm_num
    exact h.trans_eq heq
  have hreg1 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 1 + lam := by
    simpa only [one_div_one_div] using regular_euler_product_le (Real.exp lam) (1 / lam) hbeta
  have hreg2 : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) ≤ 2 * lam :=
    hreg1.trans (by linarith)
  calc
    _ ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹ *
        Real.exp ((17 / (7 * lam)) * (Real.log (p : ℝ) / p))) := by
      apply prod_le_prod hfirst
      intro p hp
      exact euler_factor_compare lam hlam p (hprime p hp) (hplog p hp)
    _ = (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) *
        Real.exp ((17 / (7 * lam)) * (∑ p ∈ P, Real.log (p : ℝ) / p)) := by
      rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    _ ≤ (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - 1 / lam))⁻¹) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hregular
    _ ≤ (2 * lam) * Real.exp (68 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_right hreg2 (Real.exp_pos _).le
    _ = _ := by ring
set_option maxHeartbeats 2400000 in
theorem rankin : ArcsMSPlan.Rankin :=
  rankin_of_euler_bound (2 * Real.exp (68 / 7 : ℝ)) shifted_euler_product_bound
end MellinWork721
end
section
namespace MellinWork721
set_option maxHeartbeats 2400000 in
theorem mellin_of
    (hscale : ArcsMSPlan.Scale)
    (hpart : ArcsMSPlan.PartSum)
    (hharm : ArcsMSPlan.SmoothHarm)
    (hfactor : ArcsMSPlan.Factor)
    (hrankin : ArcsMSPlan.Rankin)
    (hassembly : ArcsMSPlan.Assembly) : ArcsMS.Mellin := by
  intro hmstt
  exact hassembly (hpart (hscale hmstt)) hharm hfactor hrankin
end MellinWork721
end
section
namespace MellinWork721
open Finset Complex
set_option maxHeartbeats 2400000 in
theorem scale : ArcsMSPlan.Scale := by
  intro hmstt δ B C A hδ hB hC hA
  let R : ℝ := 1 + 2 * (C + 1) / δ
  have hfrac : 0 < 2 * (C + 1) / δ := div_pos (by linarith) hδ
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR : 0 < R := by linarith
  have hα : 0 < 1 / R := one_div_pos.mpr hR
  have hα1 : 1 / R ≤ 1 := (div_le_one hR).mpr hR1
  have hRE : C + 1 ≤ (δ / 2) * R := by
    dsimp [R]
    field_simp
    nlinarith
  let E : ℝ := max A B
  have hE : 0 < E := hA.trans_le (le_max_left _ _)
  obtain ⟨K, X0, h⟩ := hmstt (1 / R) E hα hα1 hE
  refine ⟨max K 0, max X0 (Real.exp 1), ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hxe : Real.exp 1 ≤ x := (le_max_right X0 (Real.exp 1)).trans hx
  have hx1 : 1 ≤ x := (by linarith [Real.exp_one_gt_two] : (1 : ℝ) ≤ Real.exp 1).trans hxe
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hH : 0 < H := (Real.rpow_pos_of_pos hx0 (δ / 2)).trans_le hHlo
  have hXR : x ^ (C + 1) ≤ H ^ R := by
    calc
      _ ≤ x ^ ((δ / 2) * R) := Real.rpow_le_rpow_of_exponent_le hx1 hRE
      _ = (x ^ (δ / 2)) ^ R := Real.rpow_mul hx0.le _ _
      _ ≤ H ^ R := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hHlo hR.le
  have hxX : x ≤ H ^ R := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (C + 1) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ H ^ R := hXR
  have hX0 : X0 ≤ H ^ R := ((le_max_left X0 (Real.exp 1)).trans hx).trans hxX
  have hlogX : Real.log x ≤ Real.log (H ^ R) := Real.log_le_log hx0 hxX
  have hqE : (q : ℝ) ≤ Real.log (H ^ R) ^ E := by
    calc
      _ ≤ Real.log x ^ B := hqB
      _ ≤ Real.log x ^ E := Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
      _ ≤ Real.log (H ^ R) ^ E :=
        Real.rpow_le_rpow (by linarith) hlogX hE.le
  have htX : |-t| ≤ H ^ R := by
    rw [abs_neg]
    exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hXR)
  have hscale : (H ^ R) ^ (1 / R) = H := by
    rw [← Real.rpow_mul hH.le]
    have heq : R * (1 / R) = 1 := by field_simp
    rw [heq, Real.rpow_one]
  have hhalf : (H ^ R) ^ ((1 / R) / 2) = H ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hH.le]
    congr 1
    field_simp
  have hsave : Real.log (H ^ R) ^ (-E) ≤ Real.log x ^ (-A) := by
    calc
      _ ≤ Real.log x ^ (-E) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogX (by linarith)
      _ ≤ Real.log x ^ (-A) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (le_max_left _ _))
  have h' := h (H ^ R) hX0 q χ hq hqE (-t) htX a b
    (by simpa only [hscale] using ha) (by simpa only [hscale] using hb)
  rw [hhalf] at h'
  calc
    _ ≤ K * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) := h'
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log (H ^ R) ^ (-E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH.le _))
        (Real.rpow_nonneg (by linarith) _)
    _ ≤ max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_left hsave (by positivity)
end MellinWork721
end
section
namespace AuditMS
set_option maxHeartbeats 2400000 in
theorem n27 : ArcsMSPlan.Scale := MellinWork721.scale
set_option maxHeartbeats 2400000 in
theorem n28 : ArcsMSPlan.PartSum := MellinWork721.partSum
set_option maxHeartbeats 2400000 in
theorem n29 : ArcsMSPlan.SmoothHarm := MellinWork721.smoothHarm
set_option maxHeartbeats 2400000 in
theorem n30 : ArcsMSPlan.Factor := MellinWork721.factor
set_option maxHeartbeats 2400000 in
theorem n31 : ArcsMSPlan.Rankin := MellinWork721.rankin
set_option maxHeartbeats 2400000 in
theorem n32 : ArcsMSPlan.Assembly := MellinWork721.assembly
set_option maxHeartbeats 2400000 in
theorem n9 : ArcsMS.Mellin := MellinWork721.mellin_of n27 n28 n29 n30 n31 n32
end AuditMS
end
section
namespace CheckAL
open ArcsAL
set_option maxHeartbeats 2400000 in
theorem mvmaj : MvMajBody := AuditAL.n9 AuditMV.n4
end CheckAL
end
section
namespace Engine
open Reg Count Dirty Matrix
def Cnu (ν : ℤ) (z : Vec) : Prop := Primitive z ∧ Int.gcd z.1 ν = 1
def M1nu (L A0 Y : ℝ) (ν : ℤ) : Set ℝ :=
  {θ | 0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ M1 L A0 Y}
noncomputable def cmpNu (L A0 Y : ℝ) (ν n : ℤ) : ℂ :=
  ∫ θ in M1nu L A0 Y ν, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
noncomputable def envNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℝ :=
  if (Dd : ℤ) ∣ det z z' then
    k.d0 / Dd * (if k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 then 1 else 0) *
      k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) *
        k.ψ1 (-((((det z z' / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ)))
  else 0
noncomputable def PsiRawNu (k : Kern) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * (if det z z' / Dd = ν * ((a : ℤ) - b) then 1 else 0)
noncomputable def PsiCompNu (k : Kern) (L A0 : ℝ) (ν : ℤ) (z z' : Vec) (Dd a b : ℕ) : ℂ :=
  (envNu k ν z z' Dd a b : ℂ) * cmpNu L A0 k.Y ν (det z z' / Dd - ν * ((a : ℤ) - b))
noncomputable def uomG (D : Setup) (ω : Omega D) (G : Finset D.S) : State D → ℂ :=
  ∑ s : State D, if pos s = D.root ∧ grp s = G then (C D : ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0
noncomputable def momentG (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (R : ℕ)
    (G : Finset D.S) : ℂ :=
  (Fintype.card (Omega D) : ℂ)⁻¹ *
    ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ ((Aom D AAA ω * (Aom D AAA ω)ᴴ) ^ R *ᵥ uomG D ω G)
def Test1r (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ Dd : ℕ, IsOmission X G Dd → k.d0 ≤ Dd → (Dd : ℝ) < 2 * k.d0 →
    ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
      k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r)
def Test2r (X : Data) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X G Dd → IsOmission X G Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * r)
end Engine
end
section
namespace EngineRoot
open Reg Count Dirty Engine Matrix
open Classical in
noncomputable def boxPts (A B : ℝ) : Finset Vec :=
  ((Finset.Icc ⌈A⌉ ⌊16 * A⌋) ×ˢ (Finset.Icc ⌈B⌉ ⌊2 * B⌋)).filter Primitive
abbrev AState (X : Data) (A B : ℝ) : Type :=
  {x : {P : Vec // P ∈ boxPts A B} × Finset (Site X) //
    IsG (setup X) x.2 ∧ ∀ q ∈ x.2, ((val q : ℕ) : ℤ) ∣ x.1.1.1}
open Classical in
noncomputable instance instFintypeAState (X : Data) (A B : ℝ) : Fintype (AState X A B) :=
  Subtype.fintype _
def posA {X : Data} {A B : ℝ} (x : AState X A B) : Vec := x.1.1.1
def grpA {X : Data} {A B : ℝ} (x : AState X A B) : Finset (Site X) := x.1.2
def JoinedG (X : Data) (G G' : Finset (Site X)) : Prop :=
  ∀ i : Fin X.K, ((G ∩ G').filter (fun q => q.1 = i)).card = X.J
noncomputable def DprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G ∩ G', val (X := X) q
noncomputable def aprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G' \ G, val (X := X) q
noncomputable def bprodG (X : Data) (G G' : Finset (Site X)) : ℕ := ∏ q ∈ G \ G', val (X := X) q
def GoodA (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X)) : Prop :=
  ∃ cP dP : ℤ, P.1 * dP - P.2 * cP = 1 ∧
    Test1r X k G (-(ν : ℝ) * cP / P.1) ∧ Test2r X G (-(ν : ℝ) * cP / P.1)
noncomputable def edgeC (X : Data) : ℝ := ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹
open Classical in
noncomputable def kNuRaw (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiRawNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0
open Classical in
noncomputable def kNuComp (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X : ℂ) * PsiCompNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0
noncomputable def KK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y => kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y
open Classical in
noncomputable def badPair (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (x y : AState X A B) : ℝ :=
  if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then 0 else 1
open Classical in
noncomputable def AAnu (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y =>
    if GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) then KK X k L A0 ν A B x y else 0
noncomputable def momentA (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) *
    ∑ x : AState X A B, ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x
noncomputable def edgeMass (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ)
    (κ : AState X A B → AState X A B → ℂ) : ℝ :=
  C (setup X) ^ 2 * ∑ x : AState X A B, ∑ y : AState X A B, ‖κ x y‖ * badPair X k ν A B x y
noncomputable def gEr (ν : ℤ) (A B s t0 r : ℝ) (z : Vec) : ℝ × ℝ :=
  (A * s * tau ((ν : ℝ) * r) z, B * t0 * tau ((ν : ℝ) * r) z - (ν : ℝ) * (z.2 : ℝ) / (A * s))
open Classical in
noncomputable def Zset (ν : ℤ) (A B T s t0 r : ℝ) : Finset Vec :=
  ((Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)).filter (fun z =>
    Cnu ν z ∧ A ≤ (gEr ν A B s t0 r z).1 ∧ (gEr ν A B s t0 r z).1 ≤ 16 * A ∧
      B ≤ (gEr ν A B s t0 r z).2 ∧ (gEr ν A B s t0 r z).2 ≤ 2 * B)
def IsRootData (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr : Data) : Prop :=
  ∃ (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z),
    Z.points = Zset ν A B T s t0 r ∧ Xr = ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩
noncomputable def sumG (X : Data) (k : Kern) (R : ℕ) : ℝ :=
  ∑ G ∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re
def rootBox : Set (ℝ × ℝ × ℝ) := Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Ico 0 1
end EngineRoot
end
section
namespace Engine
noncomputable def BFirst (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data)
    (hX : X.K = K0) : ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)))
def BHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ)
    (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern) : Prop :=
  (∀ i : Fin X.K,
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) ∧
  (X.J : ℝ) ≤ L ^ κ ∧
  1 ≤ k.Y ∧ BFirst K0 hK0 X hX ≤ cY * k.Y
def BZeroPins : Prop :=
  (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1 / 3 : ℝ)) = 0 ∧
  Real.exp 0 ^ (-(1 / 3 : ℝ)) = 1 ∧
  (0 : ℝ) ^ (1 : ℝ) = 0 ∧
  (⌊Real.exp (0 : ℝ)⌋₊ : ℕ) = 1 ∧
  (⌊(0 : ℝ) ^ (1 : ℝ)⌋₊ : ℕ) = 0 ∧
  ENNReal.ofReal (-1 : ℝ) = 0 ∧
  (∀ C : ℝ, ENNReal.ofReal (C * (0 : ℝ) ^ (-(1 / 3 : ℝ))) = 0) ∧
  (∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Dirty.Data) (hX : X.K = K0),
    0 < BFirst K0 hK0 X hX ∧
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) = 0 →
      BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) = 1))
def B : Prop :=
  BZeroPins ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      ∀ (X : Dirty.Data) (hX : X.K = K0) (k : Dirty.Kern)
        (G : Finset (Dirty.Site X)),
        Reg.IsG (Dirty.setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
        MeasureTheory.volume
          {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ≤
          ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)))
end Engine
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def RootHyp (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ)
    (X : Data) (hX : X.K = K0) (k : Kern) : Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k ∧ (∀ i : Fin X.K, c * X.w i ≤ L ^ θ) ∧
  Real.log k.Y ≤ cθ * L ^ θ ∧ k.cmp = cmpM1 L A0 k.Y ∧
  (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧ k.ψ1 = ψ
def R : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 < Cflat → 0 < cY → 0 < cθ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        1 ≤ R → (R : ℝ) ≤ Real.log x ^ (θ + 2 * κ) + 1 →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k R) rootBox ∧
        ‖momentA X k (Real.log x) A0 ν A B R -
            ((A * B / (Real.pi ^ 2 / 6) *
              ∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k R : ℝ) : ℂ)‖ ≤
          A * B * x ^ (-(1 / 4000 : ℝ))
def E : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat →
    0 < cY → 0 < cθ → (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ∃ Cedge x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        edgeMass X k ν A B (kNuRaw X k ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ))) ∧
        edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) ≤
          Cedge * (A * B) * (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) +
            x ^ (-(1 / 4000 : ℝ)))
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory
def NoOmissionWindow461 (X : Data) (k : Kern) : Prop :=
  ∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → ¬ (k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0)
def EmptyWindow461 : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B L A0 : ℝ) (n : ℕ),
    NoOmissionWindow461 X k → 1 ≤ n →
    momentA X k L A0 ν A B n = 0 ∧
    (∀ (T s t0 r : ℝ) (Xr : Data), IsRootData X ν A B T s t0 r Xr → sumG Xr k n = 0) ∧
    (∀ (T : ℝ) (Xf : ℝ → ℝ → ℝ → Data),
      (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
        IsRootData X ν A B T s t0 r (Xf s t0 r)) →
      IntegrableOn (fun p : ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n) rootBox ∧
      (∫ p in rootBox, sumG (Xf p.1 p.2.1 p.2.2) k n) = 0)
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def Z : Prop :=
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
    0 ≤ r → r < 1 →
    e1 ∈ Zset ν A B T s t0 r ∧ (∀ z ∈ Zset ν A B T s t0 r, Primitive z) ∧
    (∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
        tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16) ∧
    ∀ X : Data, ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr) ∧
  (∀ (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr Xr' : Data) (k : Kern) (R : ℕ),
    IsRootData X ν A B T s t0 r Xr → IsRootData X ν A B T s t0 r Xr' → sumG Xr k R = sumG Xr' k R)
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def A : Prop :=
  ∀ (K0 : ℕ) (κ θ A0 E0 Cflat Cmain : ℝ), 1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0))
end EngineRoot
end
section
namespace Engine
open Matrix
def H : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (A : Matrix ι ι ℂ) (f h : ι → ℂ) (R : ℕ),
    1 ≤ R →
    let B := A * Aᴴ
    (star f ⬝ᵥ (B *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ∧
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h) * Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) *
        (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) ∧
    (∀ S : Finset ι, (∀ i : ι, i ∉ S → f i = 0) →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ≤
        (∑ i ∈ S, ((B ^ R) i i).re) * ∑ i ∈ S, ‖f i‖ ^ 2) ∧
    0 ≤ Reg.normSq f ∧
    0 ≤ (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ∧
    (Reg.normSq f = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 ∧
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) = (if R = 1 then 1 else 0) ∧
      Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) = (if R = 1 then 1 else 0)) ∧
    ((star f ⬝ᵥ ((B ^ R) *ᵥ f)).re = 0 →
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 0 ∧
      (star f ⬝ᵥ ((B ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) = 0)) ∧
  (1 - 1 / (1 : ℝ) = 0) ∧
  ((1 - 1 / (1 : ℝ)) / 2 = 0) ∧
  ((0 : ℝ) ^ (0 : ℝ) = 1) ∧
  ((0 : ℝ) ^ (1 / (1 : ℝ)) = 0) ∧
  ((0 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 0) ∧
  Reg.normSq (fun _ : Fin 1 => (2 : ℂ)) = 4
end Engine
end
section
namespace EnginePair
open Reg Count Dirty Engine EngineRoot Matrix
noncomputable def pairStar (X : Data) {A B : ℝ} (M : Matrix (AState X A B) (AState X A B) ℂ)
    (f : AState X A B → ℂ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) * ∑ x : AState X A B, f x * (starRingEnd ℂ) (∑ y : AState X A B, M x y * f y)
def MomentAR : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0))
def Inputs : Prop := Engine.H ∧ EngineRoot.Z ∧ EngineRoot.EmptyWindow461 ∧ MomentAR
end EnginePair
end
section
namespace EnginePairPlan
open Reg Count Dirty Engine EngineRoot EnginePair Matrix
def RH : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0)
    (k : Kern),
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
    (2 ≤ c → 0 < Cflat → 1 < L → ∀ q q' : Site X, val q = val q' → q = q') ∧
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd →
      1 ≤ Dd ∧ (Dd : ℝ) ≤ Real.exp ((X.K : ℝ) * ((X.J : ℝ) + 1) * L ^ θ))
end EnginePairPlan
end
section
namespace EngineEnd
open Reg Count Dirty Engine EngineRoot EnginePair
noncomputable def sig (σ : ℕ → ℂ) (n : ℕ) : ℂ := ∏ p ∈ n.primeFactors, σ p
abbrev Tup (X : Data) : Type := (i : Fin X.K) → {p : ℕ // p ∈ P X i}
def aval {X : Data} (a : Tup X) : ℕ := ∏ i, (a i).1
noncomputable def wAB (X : Data) (a b : Tup X) : ℝ :=
  ∏ i : Fin X.K, (Vb X i ^ X.J)⁻¹ * (X.J.factorial : ℝ) *
    ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J, ∏ p ∈ S, (1 : ℝ) / p
noncomputable def Hnu (k : Kern) (L A0 : ℝ) (ν t : ℤ) (a b : ℕ) : ℂ :=
  (k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℂ) * cmpNu L A0 k.Y ν (t - ν * ((a : ℤ) - b))
noncomputable def Dterm (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ) (m kk r s : ℤ) : ℂ :=
  α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
    ((if (b : ℤ) * m * kk - a * r * s = ν * ((a : ℤ) - b) then 1 else 0) -
      Hnu k L A0 ν ((b : ℤ) * m * kk - a * r * s) a b)
noncomputable def Dprim (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N : ℝ) (a b : ℕ) : ℂ :=
  ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0
noncomputable def pairSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * (wAB X a b : ℂ) *
          Dprim k L A0 ν α β M N (aval a) (aval b)
      else 0
def KBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
def Inputs : Prop := KBound ∧ EnginePairPlan.RH
end EngineEnd
end
section
namespace EngineHead
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
def rawQ (ν : ℤ) (a b : ℕ) (m kk r s : ℤ) : Prop :=
  ∃ h : ℤ, 0 < h ∧ m * kk + ν = a * h ∧ r * s + ν = b * h
open Classical in
noncomputable def QXi (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0
noncomputable def QMaj (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b : ℤ) * m * kk - (aval a : ℤ) * r * s) (aval a) (aval b)
def WIn : Prop :=
  ∀ (X : Data) (a b : Tup X),
    0 ≤ wAB X a b ∧ wAB X a b ≤ 1 ∧
    1 - wAB X a b ≤ ∑ i : Fin X.K,
      ((X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2)
def OBodyIn : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        0 < M → x ^ (1 / 6 : ℝ) ≤ k.Y * M → x ^ (1 / 6 : ℝ) ≤ N → 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch * (n : ℝ) * (k.Y * M * N) * (Sa * Sb) ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
def Inputs : Prop := OBodyIn ∧ WIn
end EngineHead
end
section
namespace ArcsMJ
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd ArcsAL Complex
noncomputable def Bl (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)⁻¹ * ((Y : ℂ))⁻¹ *
    ∑ b : Tup X, sig ρ (aval b) * ((η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ)) *
      ((aval b : ℕ) : ℂ) ^ ((t : ℂ) * I)
noncomputable def Qp (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (M N : ℝ) (q s0 : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) : ℂ :=
  Bl X Y η μ ρ t * Mal M q s0 χm α t * Nbe N q χk β t
end ArcsMJ
end
section
namespace ArcsMJ
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd ArcsAL ArcsMV Complex
def ArcL2BBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bt Bm C Ad cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bt → 0 < Bm → 0 ≤ C → 0 < Ad →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ : ℝ) (q s0 : ℕ)
        (χm χk : DirichletCharacter ℂ q) (ρ : ℕ → ℂ) (α β : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ| ≤ Real.log x ^ Bm → (∀ p : ℕ, ‖ρ p‖ ≤ 1) →
        Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Bl X k.Y η0 μ ρ t‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)
def ArcL2B : Prop := ArcL2Body → ArcL2BBody
def ArcIntBody : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    2 ≤ c → 0 < κ → κ < 1 → 0 < θ → θ < 1 → 0 < Bq → 0 < Bd → 0 ≤ C → 0 < A →
    0 < cY → 0 < cX → 0 < v0 →
    ∃ (j : ℕ) (Cflat0 : ℝ), ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 CF : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ)
        (F : ℝ → ℝ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        Continuous (Function.uncurry F) →
        (∀ v s : ℝ, ‖F v s‖ ≤
          CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) →
        ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
            Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
            Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
            ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
          K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
def ArcInt : Prop := MvMajBody → ArcL2BBody → ArcIntBody
end ArcsMJ
end
section
namespace AuditRecut
set_option maxHeartbeats 2400000 in
theorem b7 : @ArcsFold.ArcsMJ.ArcInt = @ArcsMJ.ArcInt := rfl
set_option maxHeartbeats 2400000 in
theorem b9 : @ArcsFold.ArcsMJ.ArcIntBody = @ArcsMJ.ArcIntBody := rfl
set_option maxHeartbeats 2400000 in
theorem b13 : @ArcsFold.ArcsMJ.ArcL2B = @ArcsMJ.ArcL2B := rfl
end AuditRecut
end
section
namespace CheckAR
set_option maxHeartbeats 2400000 in
theorem arcL2B : ArcsMJ.ArcL2B := Eq.mp AuditRecut.b13 AuditAR.n70
set_option maxHeartbeats 2400000 in
theorem arcInt : ArcsMJ.ArcInt := Eq.mp AuditRecut.b7 AuditAR.n71
set_option maxHeartbeats 2400000 in
theorem arcIntFit : ArcsFold.ArcsMJ.ArcIntFit := AuditAR.n82
end CheckAR
end
section
namespace HeadArcs632
open MeasureTheory Set Metric
open scoped BigOperators
set_option maxHeartbeats 2400000 in
lemma dZ_mul_bound (θ : ℝ) (h : ℤ) (k : ℕ) (hk : k ≠ 0) :
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ ≤ (k : ℝ) * Dirty.dZ (θ - h / k) := by
  have hh : (((h : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h, by simp⟩
  have he : k • ((θ - h / k : ℝ) : UnitAddCircle) = k • (θ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he' : (k : ℝ) * (θ - h / k) = (k : ℝ) * θ - h := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he', AddCircle.coe_sub, hh, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  calc
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ = ‖k • ((θ - h / k : ℝ) : UnitAddCircle)‖ := by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _ ≤ (k : ℝ) * ‖((θ - h / k : ℝ) : UnitAddCircle)‖ := norm_nsmul_le
    _ = (k : ℝ) * Dirty.dZ (θ - h / k) := by rw [UnitAddCircle.norm_eq]; rfl
end HeadArcs632
end
section
namespace HeadHnu632
open MeasureTheory Set Metric
open scoped BigOperators
private def nuArc (ν : ℤ) (q : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((q : ℝ) * r)
set_option maxHeartbeats 2400000 in
private lemma nuArc_measure (ν : ℤ) (hν : ν ≠ 0) (q : ℕ) (hq : q ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) : volume.real (nuArc ν q r) ≤ 2 * q * r := by
  have hn : -(q : ℤ) * ν ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) hν
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hn).comp
    (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((q : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((q : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (-(q : ℤ) * ν) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((q : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (nuArc ν q r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)
set_option maxHeartbeats 2400000 in
lemma measure_M1nu_bound (L A0 Y : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Engine.M1nu L A0 Y ν) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (q : ℕ) (hq : q ∈ s) : q ≠ 0 ∧ (q : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hq
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hqN.trans (Nat.floor_le hQ)⟩
  have hsub : Engine.M1nu L A0 Y ν ⊆ ⋃ q ∈ s, nuArc ν q r := by
    rintro θ ⟨hθ0, hθ1, hx0, hx1, q, h, hq, hqQ, _hgcd, hd⟩
    have hq0 : q ≠ 0 := by omega
    have hqs : q ∈ s := Finset.mem_Icc.mpr ⟨hq, (Nat.le_floor_iff' hq0).mpr hqQ⟩
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((-(q : ℤ) * ν) • (θ : UnitAddCircle)) 0 ≤ (q : ℝ) * r
    rw [dist_zero_right]
    have he : (q : ℤ) • ((Int.fract (-(ν : ℝ) * θ) : ℝ) : UnitAddCircle) =
        (-(q : ℤ) * ν) • (θ : UnitAddCircle) := by
      rw [AddCircle.coe_fract, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← he]
    exact (HeadArcs632.dZ_mul_bound (Int.fract (-(ν : ℝ) * θ)) h q hq0).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q))
  have hunion : (⋃ q ∈ s, nuArc ν q r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨q, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ q ∈ s, nuArc ν q r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Engine.M1nu L A0 Y ν) ≤ volume.real (⋃ q ∈ s, nuArc ν q r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ q ∈ s, volume.real (nuArc ν q r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro q hq
      exact (nuArc_measure ν hν q (hs q hq).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs q hq).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring
end HeadHnu632
end
section
namespace MajProbe
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL ArcsMV Complex in
def MajBodyOrig : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)
set_option maxHeartbeats 2400000 in
theorem majBody : ArcsFold.ArcsMJ.MajBody = MajBodyOrig := rfl
set_option maxHeartbeats 2400000 in
theorem arcMeas : ArcsFold.ArcsMJ.ArcMeas :=
  fun L A0 Y ν hν hL hY => HeadHnu632.measure_M1nu_bound L A0 Y ν hν hL hY
end MajProbe
end
section
namespace CheckMJ
set_option maxHeartbeats 2400000 in
theorem maj : ArcsFold.ArcsMJ.Maj := AuditMJ.n12
end CheckMJ
end
section
namespace EngineHead
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
def HBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
def H : Prop := Inputs → HBody
end EngineHead
end
section
namespace EngineAsm
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open Classical in
noncomputable def EngSum (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
def EngineBody : Prop :=
  ∀ (c κ θ C D cX : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
          (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
          (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
          (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
          x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          Adm x κ M α →
          (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
          (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
          ‖EngSum X ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)
def MajBodyIn : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) η0 → (∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0) →
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ A0 → 0 ≤ C → 0 < E → 0 < cY → 0 < cθ →
    0 < cX → 0 < v0 →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 → ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k → k.η = η0 →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
        ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-E)
def VIn : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 v1 W0 : ℝ, 0 < v0 ∧ ∀ (X : Data) (i : Fin X.K),
    X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) →
    W0 ≤ X.w i → v0 ≤ Vb X i ∧ Vb X i ≤ v1
def EngAsm : Prop := EngineHead.HBody → MajBodyIn → VIn → EngineBody
end EngineAsm
end
section
namespace EngineAsm.Plan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open Classical
def Cutoffs (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ) : Prop :=
  0 < ηm ∧ 0 < ψm ∧ 4 < T0 ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0 ∧
  HasCompactSupport η0 ∧
  (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) ∧
  (∀ t : ℝ, 0 ≤ η0 t ∧ |η0 t| ≤ ηm) ∧
  (∀ (n : ℕ) (t : ℝ), 2 ≤ t → t ≤ (2 : ℝ) ^ n →
    ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
  (∀ t : ℝ, |ψ t| ≤ ψm) ∧
  (∀ t : ℝ, T0 < |t| → ψ t = 0) ∧
  (∀ t : ℝ, |t| ≤ 4 → ψ t = 1)
def PartUnity : Prop :=
  ∃ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0
def AdmBasic : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)
def Bands (c Cflat θ x : ℝ) (X : Data) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)
def ScaleFit : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat ηm x : ℝ)
    (η0 ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0),
    2 ≤ c → 0 < κ → 0 < θ → 1 ≤ Cflat → 2 ≤ Real.log x →
    (∀ t : ℝ, |η0 t| ≤ ηm) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → η0 t = 0) →
    Bands c Cflat θ x X →
    let L := Real.log x
    let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
    let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) ∧
    (∀ j : ℕ, j ∈ scales ↔ ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) ∧
    (scales.card : ℝ) ≤ 2 * K0 * L ^ θ + 2 ∧
    (∀ j ∈ scales,
      let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
      RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm L ψ X' hX k)
def DyadicSplit : Prop :=
  ∀ (X : Data) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) (η0 : ℝ → ℝ) (n : ℕ),
    (∀ a : Tup X, 2 ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ (2 : ℝ) ^ n) →
    (∀ t : ℝ, 2 ≤ t → t ≤ (2 : ℝ) ^ n →
      ∑ j ∈ Finset.range n, η0 (t / (2 : ℝ) ^ j) = 1) →
    let scales : Finset ℕ := (Finset.range n).filter
      (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
    let T : ℕ → ℂ := fun j =>
      ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j
def CauchyStep : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ),
    0 < M → 0 < N → 0 < k.Y → (|ν| : ℝ) ≤ M * N →
    (∀ i : Fin X.K, Vb X i ≠ 0) →
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0) →
    (∀ h : ℤ, ‖γ h‖ ≤ 1) →
    (∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) →
    let S : ℤ → ℂ := fun h =>
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0
    let T : ℂ :=
      ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
            γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
    (Function.support S).Finite ∧
    (∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * S h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) ∧
    T = ∑' h : ℤ, γ h * S h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖T‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖
def QEstimate : Prop :=
  ∀ (c κ θ C D cX : ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    let F : ℝ := 2 * D + 2
    let E0 : ℝ := F + 2 * C + 1
    let A0 : ℝ := E0 + 2
    let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
    ∃ hK0 : 1 ≤ K0,
      0 < E0 ∧ 1 ≤ A0 ∧ E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧
      ∀ (η0 ψ : ℝ → ℝ) (ηm ψm T0 : ℝ), Cutoffs η0 ψ ηm ψm T0 →
        ∃ v0 v1 : ℝ, 0 < v0 ∧ 0 < v1 ∧
        ∃ Cflat0 : ℝ, 1 ≤ Cflat0 ∧ 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat0 ∧
        ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
          ∃ Ch x0 : ℝ, 0 ≤ Ch ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N : ℝ)
              (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
              RootHyp K0 hK0 c κ θ A0 Cflat 4 (K0 : ℝ) ηm (Real.log x) ψ X hX k →
              k.η = η0 → X.J = ⌊Real.log x ^ κ⌋₊ →
              x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
              (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
                ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) →
                  ¬ (p : ℤ) ∣ s) →
              (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
              (∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1) ∧
              ‖QXi X k ν M N ξ α β‖ ≤ Ch * (k.Y * M * N) * Real.log x ^ (-F)
def QBound : Prop := AdmBasic → EngineHead.HBody → MajBodyIn → VIn → QEstimate
def Assembly : Prop :=
  PartUnity → AdmBasic → ScaleFit → DyadicSplit → CauchyStep → QEstimate → EngineBody
end EngineAsm.Plan
end
section
namespace AdmBasic851
open Complex
set_option maxHeartbeats 2400000 in
theorem admBasic (x κ M : ℝ) (α : ℤ → ℂ) (hα : ArcsAL.Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  rcases hα with ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg0, hformula⟩
  have hM : 0 ≤ M := by linarith
  constructor
  · intro m hm
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hw.1, hw.2.trans hM2⟩
    · have hz : α m = 0 := by rw [hformula m, if_neg hw]
      exact (hm hz).elim
  · intro m
    rw [hformula m]
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [if_pos hw]
      have hm : 0 < (m : ℝ) := lt_of_le_of_lt (hM.trans hM1) hw.1
      have hphase : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
        simp
      have hmob : ‖((ArithmeticFunction.moebius
          (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        have hh := ArithmeticFunction.abs_moebius_le_one
          (n := ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)
        rw [Complex.norm_intCast]
        exact_mod_cast hh
      split_ifs
      · simp only [mul_one, norm_mul, hphase, one_mul]
        exact mul_le_one₀ (hg0 _) (norm_nonneg _) hmob
      · simp
    · rw [if_neg hw]
      simp
end AdmBasic851
end
section
namespace EngineAsm.Gate863
set_option maxHeartbeats 2400000 in
theorem admBasic : EngineAsm.Plan.AdmBasic := AdmBasic851.admBasic
end EngineAsm.Gate863
end
section
namespace EngineAsm.AssemblyCert866
set_option maxHeartbeats 2400000 in
theorem block_regroup (M N Y P Q R : Real) (hY : Not (Y = 0)) :
    (5 * M * N / Y) * P * (Q * (Y * M * N) * R) =
      5 * Q * P * (M * N)^2 * R := by
  field_simp [hY]
  <;> ring
set_option maxHeartbeats 2400000 in
theorem half_twice (F : Real) : -F / 2 + -F / 2 = -F := by ring
end EngineAsm.AssemblyCert866
end
section
namespace Asm855
set_option maxHeartbeats 2400000 in
theorem sum_bound {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F K cX x : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hcX : 0 ≤ cX) (hx : 0 ≤ x)
    (hL : 1 ≤ L) (hθ : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 1)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F/2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * K + 1) * B * cX) * x * L ^ (-D) := by
  have hLp : 0 < L := by linarith
  have hpow : 0 ≤ L ^ (-F/2) := (Real.rpow_pos_of_pos hLp _).le
  have htheta : L ^ θ ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hθ
  have hcnt : (S.card : ℝ) ≤ (2 * K + 1) * L := by
    nlinarith [mul_le_mul_of_nonneg_left htheta (show 0 ≤ 2 * K by positivity)]
  have hcx : 0 ≤ cX * x := mul_nonneg hcX hx
  have hper : ∀ j ∈ S, ‖T j‖ ≤ B * (cX * x) * L ^ (-F/2) := by
    intro j hj
    apply (hT j hj).trans
    calc
      B * M * N * L ^ (-F/2) = (B * (M * N)) * L ^ (-F/2) := by ring
      _ ≤ (B * (cX * x)) * L ^ (-F/2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hB) hpow
  have hc : 0 ≤ B * (cX * x) * L ^ (-F/2) := by positivity
  calc
    ‖∑ j ∈ S, T j‖ ≤ ∑ j ∈ S, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, B * (cX * x) * L ^ (-F/2) := Finset.sum_le_sum hper
    _ = (S.card : ℝ) * (B * (cX * x) * L ^ (-F/2)) := by simp
    _ ≤ ((2 * K + 1) * L) *
        (B * (cX * x) * L ^ (-F/2)) := mul_le_mul_of_nonneg_right hcnt hc
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (1 - F/2) := by
      rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_one]
      ring
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (-D) := by
      have hexp : (1 : ℝ) - F/2 = -D := by rw [hF]; ring
      rw [hexp]
end Asm855
end
section
namespace EngineAsm.AssemblyHelpers866
open Filter
set_option maxHeartbeats 2400000 in
theorem large_threshold (ν : ℤ) : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
    0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
  have he := (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop
    (|(ν : ℝ)| + 1)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 he
  refine ⟨max (Real.exp 2) t, ?_⟩
  intro x hx
  have hexp : Real.exp 2 ≤ x := (le_max_left _ _).trans hx
  have hxp : 0 < x := (Real.exp_pos 2).trans_le hexp
  exact ⟨hxp, (Real.le_log_iff_exp_le hxp).2 hexp,
    ht x ((le_max_right _ _).trans hx)⟩
set_option maxHeartbeats 2400000 in
theorem mn_large (a M N : ℝ) (ha : 0 ≤ a) (hM : a + 1 ≤ M) (hN : a + 1 ≤ N) :
    0 < M ∧ 0 < N ∧ a < M * N := by
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith
  refine ⟨hMp, hNp, ?_⟩
  calc
    a < M := by linarith
    _ = M * 1 := by ring
    _ ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hMp.le
set_option maxHeartbeats 2400000 in
theorem support_pos (ν m k : ℤ) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hν : |(ν : ℝ)| ≤ M * N) (hm : M < (m : ℝ)) (hk : N < (k : ℝ)) :
    0 < m * k + ν := by
  have hmk : M * N < (m : ℝ) * (k : ℝ) :=
    (mul_lt_mul_of_pos_right hm hN).trans
      (mul_lt_mul_of_pos_left hk (hM.trans hm))
  have hreal : (0 : ℝ) < (m : ℝ) * (k : ℝ) + (ν : ℝ) := by
    linarith [neg_abs_le (ν : ℝ)]
  exact_mod_cast hreal
set_option maxHeartbeats 2400000 in
theorem block_norm (z : ℂ) (M N Y P Q q L F v1 : ℝ) (K : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hL : 0 < L)
    (hVP : P ≤ (v1 ^ 2) ^ K)
    (hsq : ‖z‖ ^ 2 ≤ (5 * M * N / Y) * P * q)
    (hq : q ≤ Q * (Y * M * N) * L ^ (-F)) :
    ‖z‖ ≤ Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2) := by
  have hs : ‖z‖ ^ 2 ≤ 5 * Q * P * (M * N) ^ 2 * L ^ (-F) := by
    calc
      _ ≤ (5 * M * N / Y) * P * q := hsq
      _ ≤ (5 * M * N / Y) * P * (Q * (Y * M * N) * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := AssemblyCert866.block_regroup M N Y P Q (L ^ (-F)) hY.ne'
  have hs' : ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := by
    apply hs.trans
    gcongr
  have hB : (Real.sqrt (5 * Q * (v1 ^ 2) ^ K)) ^ 2 = 5 * Q * (v1 ^ 2) ^ K :=
    Real.sq_sqrt (by positivity)
  have hpow : (L ^ (-F / 2)) ^ 2 = L ^ (-F) := by
    rw [sq, ← Real.rpow_add hL, AssemblyCert866.half_twice]
  apply (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp
  calc
    ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := hs'
    _ = (Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2)) ^ 2 := by
      simp only [mul_pow]
      rw [hB, hpow]
      ring
set_option maxHeartbeats 2400000 in
theorem sum_bound_two {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F cX x : ℝ) (K : ℕ)
    (hB : 0 ≤ B) (hcX : 0 ≤ cX) (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 2)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F / 2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * (K : ℝ) + 2) * B * cX) * x * L ^ (-D) := by
  have hcnt : (S.card : ℝ) ≤ 2 * ((K : ℝ) + 1 / 2) * L ^ θ + 1 := by
    nlinarith [Real.one_le_rpow hL hθ0]
  have h := Asm855.sum_bound S T B M N L θ D F ((K : ℝ) + 1 / 2) cX x
    hB (by positivity) hcX hx hL hθ1 hF hcnt hMN hT
  convert! h using 1 <;> ring
end EngineAsm.AssemblyHelpers866
end
section
namespace EngineAsm.AssemblyProof866
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open EngineAsm.Plan
open Classical
set_option maxHeartbeats 2400000 in
theorem assembly : Assembly := by
  intro hPart hAdm hFit hSplit hCS hQ
  intro c κ θ C D cX hc hκ hθ hgap hC hD hcX
  let F : ℝ := 2 * D + 2
  let E0 : ℝ := F + 2 * C + 1
  let A0 : ℝ := E0 + 2
  let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
  obtain ⟨hK0, hE, hA, hEA, hκK, hcut⟩ := hQ c κ θ C D cX hc hκ hθ hgap hC hD hcX
  obtain ⟨η0, ψ, ηm, ψm, T0, hcutoff⟩ := hPart
  obtain ⟨v0, v1, hv0, hv1, Cflat0, hC0, hClarge, hafter⟩ :=
    hcut η0 ψ ηm ψm T0 hcutoff
  refine ⟨K0, hK0, Cflat0, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨Qch, Qx0, hQch, hQx0, hbound⟩ := hafter Cflat hCf ν hν
  let B := Real.sqrt (5 * Qch * (v1 ^ 2) ^ K0)
  let Ch := (2 * (K0 : ℝ) + 2) * B * cX
  obtain ⟨xlarge, hlarge⟩ : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
      0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
    exact AssemblyHelpers866.large_threshold ν
  refine ⟨Ch, max Qx0 xlarge, ?_⟩
  intro x hx X hX M N γ ξ α β hb hs hlo hhi hM hN hMN hγ hξ hα hβ hβnorm
  have hxQ : Qx0 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxp, hL, hr⟩ := hlarge x ((le_max_right _ _).trans hx)
  let L := Real.log x
  let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
  have hbands : Bands c Cflat θ x X := ⟨hb, hs, hlo, hhi⟩
  have hηbd : ∀ t : ℝ, |η0 t| ≤ ηm := fun t => hcutoff.2.2.2.2.2.2.1 t |>.2
  have hηsupp : ∀ t : ℝ, t < 1 ∨ 4 < t → η0 t = 0 := hcutoff.2.2.2.2.2.1
  let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
  let scales : Finset ℕ := (Finset.range n).filter
    (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
  obtain ⟨hav, hscales, hcard, hroot⟩ := hFit K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX
    hc hκ hθ (hC0.trans hCf) hL hηbd hηsupp hbands
  let T : ℕ → ℂ := fun j =>
    ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
          γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
  have hdecomp : EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j :=
    hSplit X ν M N γ ξ α β η0 n hav (hcutoff.2.2.2.2.2.2.2.1 n)
  obtain ⟨hMp, hNp, habslt⟩ := AssemblyHelpers866.mn_large |(ν : ℝ)| M N
    (abs_nonneg _) (hr.trans hM) (hr.trans hN)
  have habs : |(ν : ℝ)| ≤ M * N := habslt.le
  have hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν := by
    intro m _ kk _ hm hk
    exact AssemblyHelpers866.support_pos ν m kk M N hMp hNp habs
      ((hAdm x κ M α hα).1 m hm).1 (hβ kk hk).1
  have hT : ∀ j ∈ scales, ‖T j‖ ≤ B * M * N * L ^ (-F / 2) := by
    intro j hj
    let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
    obtain ⟨hV, hQest⟩ := hbound x hxQ X' hX k M N ξ α β (hroot j hj)
      rfl rfl hM hN hMN hξ hα hβ hβnorm
    have hVnz : ∀ i : Fin X'.K, Vb X' i ≠ 0 := by
      intro i
      exact ne_of_gt (hv0.trans_le (hV i).1)
    have hsq := (hCS X' k ν M N γ ξ α β hMp hNp (by dsimp [k]; positivity)
      habs hVnz hηsupp hγ hpos).2.2.2.2.2.2
    change ‖T j‖ ^ 2 ≤ _ at hsq
    have hVP : (∏ i : Fin X'.K, Vb X' i ^ 2) ≤ (v1 ^ 2) ^ K0 := by
      calc
        _ ≤ ∏ _i : Fin X'.K, v1 ^ 2 := by
          apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
          intro i _
          exact (sq_le_sq₀ (hv0.trans_le (hV i).1).le hv1.le).2 (hV i).2
        _ = _ := by simp [X', hX]
    exact AssemblyHelpers866.block_norm (T j) M N k.Y (∏ i : Fin X'.K, Vb X' i ^ 2)
      Qch ‖QXi X' k ν M N ξ α β‖ L F v1 K0 hMp hNp (by dsimp [k]; positivity)
      (by positivity) hQch (by dsimp [L]; linarith) hVP hsq hQest
  rw [hdecomp]
  exact AssemblyHelpers866.sum_bound_two scales T B M N L θ D F cX x K0
    (Real.sqrt_nonneg _) hcX.le hxp.le (by dsimp [L]; linarith) hθ.le (by linarith)
    rfl hcard hMN hT
end EngineAsm.AssemblyProof866
end
section
namespace Cauchy852
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open ComplexConjugate
open Classical
set_option maxHeartbeats 2400000 in
theorem aval_pos (X : Data) (a : Tup X) : 0 < aval a := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h2 := (a i).2
  unfold P at h2
  exact (Finset.mem_filter.1 h2).2.pos
set_option maxHeartbeats 2400000 in
theorem aval_int_pos (X : Data) (a : Tup X) : (0 : ℤ) < ((aval a : ℕ) : ℤ) := by
  exact_mod_cast aval_pos X a
set_option maxHeartbeats 2400000 in
theorem aval_int_ne (X : Data) (a : Tup X) : ((aval a : ℕ) : ℤ) ≠ 0 :=
  (aval_int_pos X a).ne'
noncomputable def Sf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (h : ℤ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0
noncomputable def Tf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
        γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
noncomputable def Af (X : Data) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a : Tup X) (h : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0
noncomputable def cf (X : Data) (k : Kern) (ξ : ℕ → ℂ) (a : Tup X) : ℂ :=
  sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ)
set_option maxHeartbeats 2400000 in
theorem Sf_eq (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (h : ℤ) :
    Sf X k ν M N ξ α β h = ∑ a : Tup X, cf X k ξ a * Af X ν M N α β a h := rfl
noncomputable def Hs (X : Data) (ν : ℤ) (M N : ℝ) : Finset ℤ :=
  ((Finset.univ : Finset (Tup X)) ×ˢ
      (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)).image
    (fun p => (p.2.1 * p.2.2 + ν) / ((aval p.1 : ℕ) : ℤ))
set_option maxHeartbeats 2400000 in
theorem mem_Hs {X : Data} {ν : ℤ} {M N : ℝ} (a : Tup X) {m kk h : ℤ}
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) (hk : kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋)
    (he : m * kk + ν = ((aval a : ℕ) : ℤ) * h) : h ∈ Hs X ν M N := by
  unfold Hs
  rw [Finset.mem_image]
  refine ⟨(a, m, kk), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hm, hk⟩
  · show (m * kk + ν) / ((aval a : ℕ) : ℤ) = h
    rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]
set_option maxHeartbeats 2400000 in
theorem Sf_eq_zero_of_not_mem {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ}
    {α β : ℤ → ℂ} {h : ℤ} (hh : h ∉ Hs X ν M N) : Sf X k ν M N ξ α β h = 0 := by
  rw [Sf_eq]
  apply Finset.sum_eq_zero
  intro a _
  have : Af X ν M N α β a h = 0 := by
    unfold Af
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro kk hk
    rw [if_neg]
    intro he
    exact hh (mem_Hs a hm hk he)
  rw [this, mul_zero]
set_option maxHeartbeats 2400000 in
theorem swap4 {ι κ μ ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (f : ι → κ → μ → ρ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, f i j l q =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ i ∈ s, f i j l q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
set_option maxHeartbeats 2400000 in
theorem swap5 {ι κ μ ρ τ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (w : Finset τ) (f : ι → κ → μ → ρ → τ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, f i j l q p =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, ∑ i ∈ s, f i j l q p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
set_option maxHeartbeats 2400000 in
theorem T_eq_sum (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) :
    Tf X k ν M N γ ξ α β = ∑ h ∈ Hs X ν M N, γ h * Sf X k ν M N ξ α β h := by
  unfold Tf Sf
  simp only [Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  by_cases hd : ((aval a : ℕ) : ℤ) ∣ m * kk + ν
  · rw [if_pos hd, Finset.sum_eq_single ((m * kk + ν) / ((aval a : ℕ) : ℤ))]
    · rw [if_pos (Int.mul_ediv_cancel' hd).symm]
      ring
    · intro h _ hne
      rw [if_neg, mul_zero, mul_zero]
      intro he
      apply hne
      rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]
    · intro hn
      exact absurd (mem_Hs a hm hk (Int.mul_ediv_cancel' hd).symm) hn
  · rw [if_neg hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg, mul_zero, mul_zero]
    intro he
    exact hd ⟨h, he⟩
set_option maxHeartbeats 2400000 in
theorem L_ab (a b : ℕ) (ha : 0 < a) (ν : ℤ) (Im In H : Finset ℤ)
    (hH : ∀ m ∈ Im, ∀ kk ∈ In, ∀ h : ℤ, m * kk + ν = (a : ℤ) * h → h ∈ H)
    (α β : ℤ → ℂ) :
    ∑ h ∈ H.filter (fun h => 0 < h),
      (∑ m ∈ Im, ∑ kk ∈ In, if m * kk + ν = (a : ℤ) * h then α m * β kk else 0) *
      conj (∑ r ∈ Im, ∑ s ∈ In, if r * s + ν = (b : ℤ) * h then α r * β s else 0)
    = ∑ m ∈ Im, ∑ kk ∈ In, ∑ r ∈ Im, ∑ s ∈ In,
        if rawQ ν a b m kk r s then α m * conj (α r) * β kk * conj (β s) else 0 := by
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [swap5]
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hq : rawQ ν a b m kk r s
  · obtain ⟨h0, h0pos, e1, e2⟩ := hq
    rw [if_pos ⟨h0, h0pos, e1, e2⟩, Finset.sum_eq_single h0]
    · rw [if_pos e1, if_pos e2, map_mul]
      ring
    · intro h _ hne
      rw [if_neg, zero_mul]
      intro he
      apply hne
      exact mul_left_cancel₀ ha' (he.symm.trans e1)
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_filter]
      exact ⟨hH m hm kk hk h0 e1, h0pos⟩
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro h hh
    rw [Finset.mem_filter] at hh
    by_cases e1 : m * kk + ν = (a : ℤ) * h
    · by_cases e2 : r * s + ν = (b : ℤ) * h
      · exact absurd ⟨h, hh.2, e1, e2⟩ hq
      · rw [if_neg e2, map_zero, mul_zero]
    · rw [if_neg e1, zero_mul]
set_option maxHeartbeats 2400000 in
theorem quad (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    ∑ h ∈ (Hs X ν M N).filter (fun h => 0 < h),
        Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0 := by
  have e1 : ∀ h, Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
      ∑ a : Tup X, ∑ b : Tup X, (cf X k ξ a * conj (cf X k ξ b)) *
        (Af X ν M N α β a h * conj (Af X ν M N α β b h)) := by
    intro h
    rw [Sf_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl fun h _ => e1 h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  have hL := L_ab (aval a) (aval b) (aval_pos X a) ν (Finset.Icc (1 : ℤ) ⌊2 * M⌋)
    (Finset.Icc (1 : ℤ) ⌊2 * N⌋) (Hs X ν M N)
    (fun m hm kk hk h he => mem_Hs a hm hk he) α β
  unfold Af
  rw [hL]
  congr 1
  unfold cf
  rw [map_mul, Complex.conj_ofReal]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
theorem support_bound {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ} {α β : ℤ → ℂ}
    (hY : 0 < k.Y) (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν)
    (h : ℤ) (hS : Sf X k ν M N ξ α β h ≠ 0) :
    0 < h ∧ (h : ℝ) * k.Y ≤ 4 * M * N + ν := by
  rw [Sf_eq] at hS
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hηa : k.η ((aval a : ℝ) / k.Y) ≠ 0 := by
    intro h0
    apply ha
    unfold cf
    rw [h0]
    simp
  have hA : Af X ν M N α β a h ≠ 0 := right_ne_zero_of_mul ha
  unfold Af at hA
  obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  obtain ⟨kk, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  have he : m * kk + ν = ((aval a : ℕ) : ℤ) * h := by
    by_contra hne
    rw [if_neg hne] at hk'
    exact hk' rfl
  rw [if_pos he] at hk'
  have hp := hpos m hm kk hk (left_ne_zero_of_mul hk') (right_ne_zero_of_mul hk')
  have hApos := aval_int_pos X a
  have hhpos : 0 < h := by
    rw [he] at hp
    exact pos_of_mul_pos_right hp hApos.le
  refine ⟨hhpos, ?_⟩
  have hge : 1 ≤ (aval a : ℝ) / k.Y := by
    by_contra hlt
    push_neg at hlt
    exact hηa (hη _ (Or.inl hlt))
  have hYa : k.Y ≤ (aval a : ℝ) := by
    rwa [le_div_iff₀ hY, one_mul] at hge
  have hm1 := Finset.mem_Icc.1 hm
  have hk1 := Finset.mem_Icc.1 hk
  have hmR : (m : ℝ) ≤ 2 * M := le_trans (Int.cast_le.2 hm1.2) (Int.floor_le _)
  have hkR : (kk : ℝ) ≤ 2 * N := le_trans (Int.cast_le.2 hk1.2) (Int.floor_le _)
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1.1
  have hk0 : (1 : ℝ) ≤ kk := by exact_mod_cast hk1.1
  have heR : (m : ℝ) * kk + ν = (aval a : ℝ) * h := by exact_mod_cast he
  have hh1 : (0 : ℝ) < h := by exact_mod_cast hhpos
  have hmk : (m : ℝ) * kk ≤ 2 * M * (2 * N) :=
    mul_le_mul hmR hkR (by linarith) (by linarith)
  calc (h : ℝ) * k.Y ≤ (h : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left hYa hh1.le
    _ = (m : ℝ) * kk + ν := by rw [heR]; ring
    _ ≤ 4 * M * N + ν := by linarith
set_option maxHeartbeats 2400000 in
theorem main (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < k.Y) (hν : (|ν| : ℝ) ≤ M * N)
    (hV : ∀ i : Fin X.K, Vb X i ≠ 0)
    (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) :
    (Function.support (Sf X k ν M N ξ α β)).Finite ∧
    (∀ h : ℤ, Sf X k ν M N ξ α β h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * Sf X k ν M N ξ α β h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖Sf X k ν M N ξ α β h‖ ^ 2) ∧
    Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * Sf X k ν M N ξ α β h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖Sf X k ν M N ξ α β h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖ := by
  set S := Sf X k ν M N ξ α β with hSdef
  set H := Hs X ν M N with hHdef
  have hSH : ∀ h, h ∉ H → S h = 0 := fun h hh => Sf_eq_zero_of_not_mem hh
  have hνle : (ν : ℝ) ≤ (|ν| : ℝ) := by
    have := le_abs_self (ν : ℝ)
    simpa using this
  have h2 : ∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y := by
    intro h hS
    obtain ⟨hp, hle⟩ := support_bound hY hη hpos h hS
    refine ⟨hp, ?_⟩
    rw [le_div_iff₀ hY]
    linarith
  have h1 : (Function.support S).Finite := by
    apply (Finset.finite_toSet H).subset
    intro h hh
    by_contra hn
    exact hh (hSH h hn)
  have h3 : Summable (fun h : ℤ => γ h * S h) := by
    apply summable_of_ne_finset_zero (s := H)
    intro h hh
    rw [hSH h hh, mul_zero]
  have h4 : Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := H.subtype (fun h => 0 < h))
    intro h hh
    rw [Finset.mem_subtype] at hh
    rw [hSH h hh, norm_zero]
    ring
  have h5 : Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * S h := by
    rw [tsum_eq_sum (s := H) (fun h hh => by rw [hSH h hh, mul_zero])]
    exact T_eq_sum X k ν M N γ ξ α β
  have hR : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      ∑ h ∈ H.filter (fun h => 0 < h), ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := H.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSH h hh, norm_zero]
      ring)]
    exact Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)
  have hP0 : ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (hV i)
  have h6 : (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β := by
    rw [hR]
    unfold QXi
    rw [mul_inv_cancel_left₀ hP0, ← quad X k ν M N ξ α β]
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.mul_conj']
  set z : ℝ := (4 * M * N + (|ν| : ℝ)) / k.Y with hzdef
  set I : Finset ℤ := Finset.Icc (1 : ℤ) ⌊z⌋ with hIdef
  have hSI : ∀ h, h ∉ I → S h = 0 := by
    intro h hh
    by_contra hne
    obtain ⟨hp, hle⟩ := h2 h hne
    apply hh
    rw [Finset.mem_Icc]
    exact ⟨hp, Int.le_floor.2 hle⟩
  have hT : Tf X k ν M N γ ξ α β = ∑ h ∈ I, γ h * S h := by
    rw [h5, tsum_eq_sum (s := I) (fun h hh => by rw [hSI h hh, mul_zero])]
  have hR' : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 = ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := I.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSI h hh, norm_zero]
      ring)]
    refine (Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)).trans ?_
    rw [Finset.filter_true_of_mem]
    intro h hh
    have := (Finset.mem_Icc.1 hh).1
    omega
  have hRnn : 0 ≤ ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
    tsum_nonneg fun h => sq_nonneg _
  have hPnn : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) :=
    Finset.prod_nonneg fun i _ => sq_nonneg _
  have hRP : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
    have := congrArg (fun w : ℂ => ‖w‖) h6
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRnn,
      Real.norm_of_nonneg hPnn] at this
    exact this
  have hCS : ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [hT]
    calc ‖∑ h ∈ I, γ h * S h‖ ^ 2 ≤ (∑ h ∈ I, ‖S h‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc ‖∑ h ∈ I, γ h * S h‖ ≤ ∑ h ∈ I, ‖γ h * S h‖ := norm_sum_le _ _
            _ ≤ ∑ h ∈ I, ‖S h‖ := by
              apply Finset.sum_le_sum
              intro h _
              rw [norm_mul]
              calc ‖γ h‖ * ‖S h‖ ≤ 1 * ‖S h‖ :=
                    mul_le_mul_of_nonneg_right (hγ h) (norm_nonneg _)
                _ = ‖S h‖ := one_mul _
      _ ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hz0 : 0 ≤ z := by
    rw [hzdef]
    apply div_nonneg _ hY.le
    have : (0 : ℝ) ≤ (|ν| : ℝ) := by positivity
    positivity
  have hcard : (I.card : ℝ) ≤ 5 * M * N / k.Y := by
    have hcz : (I.card : ℝ) ≤ z := by
      rw [hIdef, Int.card_Icc, add_sub_cancel_right]
      have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.2 hz0
      have hc : ((⌊z⌋.toNat : ℕ) : ℝ) = ((⌊z⌋ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
      rw [hc]
      exact Int.floor_le z
    calc (I.card : ℝ) ≤ z := hcz
      _ ≤ 5 * M * N / k.Y := by
        rw [hzdef]
        apply div_le_div_of_nonneg_right _ hY.le
        linarith
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  calc ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := hCS
    _ = (I.card : ℝ) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 := by rw [hR']
    _ ≤ (5 * M * N / k.Y) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hRnn
    _ = (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
        rw [hRP]
        ring
set_option maxHeartbeats 2400000 in
theorem cauchyStep : EngineAsm.Plan.CauchyStep := by
  intro X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos
  exact main X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos
end Cauchy852
end
section
namespace EngAsmRoot869
open EngineAsm
set_option maxHeartbeats 2400000 in
theorem engAsm (hPU : Plan.PartUnity) (hAdm : Plan.AdmBasic) (hSF : Plan.ScaleFit)
    (hDS : Plan.DyadicSplit) (hCS : Plan.CauchyStep) (hQB : Plan.QBound)
    (hAsm : Plan.Assembly) : EngineAsm.EngAsm :=
  fun hH hMaj hV => hAsm hPU hAdm hSF hDS hCS (hQB hAdm hH hMaj hV)
end EngAsmRoot869
end
section
namespace EngineAsm.Audit860
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open Classical
set_option maxHeartbeats 2400000 in
theorem dyadicSplit : Plan.DyadicSplit := by
  intro X ν M N γ ξ α β η0 n hA hpart
  dsimp only
  rw [Finset.sum_filter_of_ne]
  · unfold EngSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h := hpart (aval a : ℝ) (hA a).1 (hA a).2
    have hc : ∑ j ∈ Finset.range n, ((η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h
    rw [hc, mul_one]
  · intro j _ hj
    by_contra hne
    push Not at hne
    apply hj
    apply Finset.sum_eq_zero
    intro a _
    rw [hne a]
    simp
set_option maxHeartbeats 2400000 in
theorem prime_facts {X : Data} {c : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (a : Tup X) (i : Fin X.K) :
    2 ≤ (a i).val ∧ Real.exp (X.w i) < ((a i).val : ℝ) ∧
      ((a i).val : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp := Finset.mem_filter.mp (a i).property
  have hb := hp.1
  rw [hband i] at hb
  have hf := Finset.mem_filter.mp hb
  refine ⟨hp.2.two_le, hf.2.2, ?_⟩
  have hn : (a i).val ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have h := Finset.mem_range.mp hf.1
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)
set_option maxHeartbeats 2400000 in
theorem aval_pos' (X : Data) (a : Tup X) : 0 < aval a := by
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (a i).property).2.pos
set_option maxHeartbeats 2400000 in
theorem prime_le_aval' (X : Data) (a : Tup X) (i : Fin X.K) : (a i).val ≤ aval a := by
  apply Nat.le_of_dvd (aval_pos' X a)
  exact Finset.dvd_prod_of_mem (fun i : Fin X.K => (a i).val) (Finset.mem_univ i)
set_option maxHeartbeats 2400000 in
theorem aval_le_exp {X : Data} {c θ L : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hupper : ∀ i : Fin X.K, c * X.w i ≤ L ^ θ) (a : Tup X) :
    (aval a : ℝ) ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
  calc
    (aval a : ℝ) = ∏ i : Fin X.K, ((a i).val : ℝ) := by simp [aval]
    _ ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) := by
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _; exact (prime_facts hband a i).2.2
    _ = Real.exp (∑ i : Fin X.K, c * X.w i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ i : Fin X.K, c * X.w i) ≤ ∑ _i : Fin X.K, L ^ θ :=
          Finset.sum_le_sum (fun i _ => hupper i)
        _ = (X.K : ℝ) * L ^ θ := by simp
set_option maxHeartbeats 2400000 in
theorem active_ratio' {eta : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, (t < 1 ∨ 4 < t) → eta t = 0)
    {a Y : ℝ} (hY : 0 < Y) (ha : eta (a / Y) ≠ 0) : Y ≤ a ∧ a ≤ 4 * Y := by
  have hl : 1 ≤ a / Y := by
    by_contra h; exact ha (hsupp _ (Or.inl (lt_of_not_ge h)))
  have hu : a / Y ≤ 4 := by
    by_contra h; exact ha (hsupp _ (Or.inr (lt_of_not_ge h)))
  constructor
  · simpa using (le_div_iff₀ hY).mp hl
  · exact (div_le_iff₀ hY).mp hu
set_option maxHeartbeats 2400000 in
theorem scaleFit : Plan.ScaleFit := by
  intro K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX hc hκ hθ hCflat hLx hη hsupp hB
  obtain ⟨hband, hspacing, hstart, hupper⟩ := hB
  dsimp only
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hLθ : (0 : ℝ) ≤ Real.log x ^ θ := Real.rpow_nonneg hL0.le θ
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2p : (0 : ℝ) < Real.log 2 := by linarith
  have hy0 : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ / Real.log 2 := by positivity
  have hpowc : Real.exp ((K0 : ℝ) * Real.log x ^ θ) ≤
      (2 : ℝ) ^ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hce := Nat.le_ceil ((K0 : ℝ) * Real.log x ^ θ / Real.log 2)
    have he : (K0 : ℝ) * Real.log x ^ θ =
        Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := by
      field_simp
    calc (K0 : ℝ) * Real.log x ^ θ
        = Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := he
      _ ≤ Real.log 2 * (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hce hlog2p.le
  have hXK : (X.K : ℝ) = (K0 : ℝ) := by rw [hX]
  have havalexp : ∀ a : Tup X, (aval a : ℝ) ≤ Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
    intro a; rw [← hXK]; exact aval_le_exp hband hupper a
  have hfirst : ∀ a : Tup X, (2 : ℝ) ≤ (aval a : ℝ) ∧
      Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) < (aval a : ℝ) := by
    intro a
    have hp := prime_facts hband a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))
    have hle : ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) ≤ (aval a : ℝ) := by
      exact_mod_cast prime_le_aval' X a _
    have h2 : (2 : ℝ) ≤ ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) := by
      exact_mod_cast hp.1
    exact ⟨h2.trans hle, hp.2.1.trans_le hle⟩
  have hactive : ∀ j : ℕ, (∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) →
      j ≤ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rintro j ⟨a, ha⟩
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have h := (hr.1.trans (havalexp a)).trans hpowc
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(hfirst a).1, (havalexp a).trans (hpowc.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _)
  · intro j
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hj
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hactive j hj)), hj⟩
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) ?_
    rw [Finset.card_range]
    push_cast
    have hce : (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) <
        (K0 : ℝ) * Real.log x ^ θ / Real.log 2 + 1 := Nat.ceil_lt_add_one hy0
    have hyle : (K0 : ℝ) * Real.log x ^ θ / Real.log 2 ≤ 2 * K0 * Real.log x ^ θ := by
      rw [div_le_iff₀ hlog2p]
      have : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ := by positivity
      nlinarith
    linarith
  · intro j hj
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hj
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have hapos : (0 : ℝ) < (aval a : ℝ) := by exact_mod_cast aval_pos' X a
    refine ⟨⟨hband, hspacing, hstart, ?_, ?_, ?_⟩, hupper, ?_, rfl, hη, hsupp, rfl⟩
    · exact Nat.floor_le (Real.rpow_nonneg hL0.le κ)
    · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · show Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) ≤ 4 * (2 : ℝ) ^ j
      exact ((hfirst a).2.le.trans hr.2)
    · show Real.log ((2 : ℝ) ^ j) ≤ (K0 : ℝ) * Real.log x ^ θ
      exact (Real.log_le_log hY hr.1).trans ((Real.log_le_iff_le_exp hapos).mpr (havalexp a))
end EngineAsm.Audit860
end
section
namespace QBound857
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open EngineAsm EngineAsm.Plan
set_option maxHeartbeats 2400000 in
theorem asym (a : ℝ) : ∃ x3 : ℝ, ∀ x : ℝ, x3 ≤ x →
    Real.log (Real.log x) * a ≤ Real.log x * (1 / 4000) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 4000)).def one_pos
  obtain ⟨x3, hx3⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x3 (Real.exp 1), fun x hx => ?_⟩
  have he : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hb := hx3 x (le_trans (le_max_left _ _) hx)
  simp only [Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (Real.rpow_nonneg hLpos.le _), abs_of_nonneg (Real.rpow_nonneg hxpos.le _),
    one_mul] at hb
  have h2 := Real.log_le_log (Real.rpow_pos_of_pos hLpos a) hb
  rw [Real.log_rpow hLpos, Real.log_rpow hxpos] at h2
  linarith
set_option maxHeartbeats 2400000 in
theorem bracket_le (L x BF w0 C E0 A0 F Cflat Ch P : ℝ) (hL : 1 ≤ L) (hx : 0 < x)
    (hBF : BF = Real.exp w0) (hE0 : E0 = F + 2 * C + 1)
    (hCf : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat)
    (hw0 : Cflat * Real.log L ≤ w0)
    (hasym : Real.log L * (2 * C + 1 + F) ≤ Real.log x * (1 / 4000)) (hP : 0 ≤ P) :
    Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) * BF ^ (-(1 / 3 : ℝ)) +
      x ^ (-(1 / 4000 : ℝ)))) ≤ max Ch 0 * P * (3 * L ^ (-F)) := by
  subst hBF
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have h1 : (1 * L ^ C) ^ 2 * L = L ^ (2 * C + 1) := by
    rw [one_mul, sq, ← Real.rpow_add hLpos, show 2 * C + 1 = (C + C) + 1 by ring,
      Real.rpow_add hLpos (C + C) 1, Real.rpow_one]
  have t1 : L ^ (2 * C + 1) * L ^ (-E0) = L ^ (-F) := by
    rw [← Real.rpow_add hLpos, hE0]
    congr 1
    ring
  have t2 : L ^ (2 * C + 1) * (L ^ (3 * A0 + 3) * Real.exp w0 ^ (-(1 / 3 : ℝ))) ≤
      L ^ (-F) := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hLpos,
      Real.rpow_def_of_pos hLpos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hCf hlL, hw0]
  have t3 : L ^ (2 * C + 1) * x ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-F) := by
    rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hLpos,
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith [hasym]
  have hG0 : 0 ≤ (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) := by
    rw [h1]
    exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg (Real.rpow_nonneg hLpos.le _)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hLpos.le _)
        (Real.rpow_nonneg (Real.exp_pos _).le _)) (Real.rpow_nonneg hx.le _)))
  have hG3 : (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
      Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ)))) ≤ 3 * L ^ (-F) := by
    rw [h1, mul_add, mul_add]
    linarith [t1, t2, t3]
  calc Ch * P * (1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))
      = (Ch * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) := by ring
    _ ≤ (max Ch 0 * P) * ((1 * L ^ C) ^ 2 * L * (L ^ (-E0) + (L ^ (3 * A0 + 3) *
        Real.exp w0 ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hG0
    _ ≤ (max Ch 0 * P) * (3 * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hG3 (mul_nonneg (le_max_right _ _) hP)
set_option maxHeartbeats 2400000 in
theorem qBound : QBound := by
  unfold QBound QEstimate
  intro hAdm hH hMaj hV
  intro c κ θ C D cX hc hκ hθ hθκ hC hD hcX
  intro F E0 A0 K0
  have hFdef : F = 2 * D + 2 := rfl
  have hE0def : E0 = F + 2 * C + 1 := rfl
  have hA0def : A0 = E0 + 2 := rfl
  have hK0 : 1 ≤ K0 := le_max_left _ _
  have hFpos : 0 < F := by linarith
  have hE0 : 0 < E0 := by linarith
  have hA0 : 1 ≤ A0 := by linarith
  have hE0A0 : E0 + 1 < A0 := by linarith
  have hK0pos : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hK0)
  have hK0nn : (0 : ℝ) ≤ (K0 : ℝ) := hK0pos.le
  have hK0κ : 2 * E0 + 2 ≤ κ * (K0 : ℝ) := by
    have h1 : (2 * E0 + 2) / κ ≤ (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 * E0 + 2) / κ⌉₊ : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    have h3 := (div_le_iff₀ hκ).1 (le_trans h1 h2)
    linarith
  refine ⟨hK0, hE0, hA0, hE0A0, hK0κ, ?_⟩
  intro η0 ψ ηm ψm T0 hCut
  obtain ⟨_hηm, _hψm, _hT0, hη0s, _hη0c, hη0z, _hη0b, _hη0p, hψs, hψc, hψb, hψT, hψ1⟩ := hCut
  obtain ⟨v0, v1, W0, hv0, hVb⟩ := hV c hc
  refine ⟨v0, max v1 1, hv0, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  obtain ⟨Cm, hCm⟩ := hMaj K0 hK0 c κ θ A0 C F 4 (K0 : ℝ) ηm cX v0 η0 ψ hη0s hη0z hψs hψc
    hc hκ hθ hθκ hA0 hC hFpos (by norm_num) hK0pos hcX hv0
  refine ⟨max (max 1 (20 * ((K0 : ℝ) + 3 * A0 + E0 + 2))) Cm,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro Cflat hCflat ν hν
  have hCf1 : 1 ≤ Cflat := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCflat
  have hCf20 : 20 * ((K0 : ℝ) + 3 * A0 + E0 + 2) ≤ Cflat :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCflat
  have hCfm : Cm ≤ Cflat := le_trans (le_max_right _ _) hCflat
  have hCf3 : 3 * (2 * C + 4 + 3 * A0 + F) ≤ Cflat := by
    nlinarith [hCf20, hK0nn, hA0, hE0, hE0def]
  obtain ⟨Ch1, x1, hH1⟩ := hH ν K0 hK0 c κ θ A0 E0 Cflat 4 (K0 : ℝ) ηm ψm T0 v0 ψ
    hψs hψc hψb hψT hψ1 hν hc hκ hθ hθκ hE0 hE0A0 hK0κ hCf20 (by norm_num) hK0pos hv0
  obtain ⟨Ch2, x2, hM2⟩ := hCm Cflat hCfm ν hν
  obtain ⟨x3, hx3⟩ := asym (2 * C + 1 + F)
  refine ⟨3 * max Ch1 0 + max Ch2 0,
    max (max (max 2 x1) (max x2 x3)) (max cX (Real.exp (Real.exp (max W0 0)))),
    add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_max_right _ _),
    le_trans (le_max_left 2 x1) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hkη hJ hM hN hMN hξ hAdmα hβ hβb
  have hxa : max (max 2 x1) (max x2 x3) ≤ x := le_trans (le_max_left _ _) hx
  have hxb : max cX (Real.exp (Real.exp (max W0 0))) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxa
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxa
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxa
  have hxcX : cX ≤ x := le_trans (le_max_left _ _) hxb
  have hxW : Real.exp (Real.exp (max W0 0)) ≤ x := le_trans (le_max_right _ _) hxb
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxW
  have hLW : Real.exp (max W0 0) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxW
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (le_max_right _ _)) hLW
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hlLW : max W0 0 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hLW
    rwa [Real.log_exp] at this
  have hlL0 : 0 ≤ Real.log (Real.log x) := le_trans (le_max_right _ _) hlLW
  obtain ⟨⟨hband, _hspace, hstart, _hJle, hY1, _hBF⟩, _hup, _hlogY, _hcmp, _hηb, _hηz, _hψeq⟩ :=
    id hRoot
  have hVi : ∀ i : Fin X.K, v0 ≤ Vb X i ∧ Vb X i ≤ v1 := by
    intro i
    apply hVb X i (hband i)
    have h1 : Real.log (Real.log x) ≤ Cflat * Real.log (Real.log x) :=
      le_mul_of_one_le_left hlL0 hCf1
    linarith [hstart i, le_max_left W0 0]
  have hv0i : ∀ i : Fin X.K, v0 ≤ Vb X i := fun i => (hVi i).1
  refine ⟨fun i => ⟨(hVi i).1, le_trans (hVi i).2 (le_max_left _ _)⟩, ?_⟩
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hAdmα
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hMN2 : M * N ≤ x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc M * N ≤ cX * x := hMN
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxcX hxpos.le
      _ = x ^ 2 := by ring
  have hP : 0 ≤ k.Y * M * N :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hY1) hMpos.le) hNpos.le
  have hHB := hH1 x hx1 X hX k M N 1 (Real.log x ^ C) ξ α β hRoot hJ hv0i hM hN hMN2 hξ
    (fun m hm => ⟨(hαs m hm).1.le, (hαs m hm).2⟩) hαb
    (fun s hs => ⟨(hβ s hs).1.le, (hβ s hs).2.1, (hβ s hs).2.2⟩) hβb
  have hMB := hM2 x hx2 X hX k M N ξ α β hRoot hkη hv0i hM hN hMN hξ hAdmα hβ hβb
  have hBr := bracket_le (Real.log x) x (BFirst K0 hK0 X hX)
    (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) C E0 A0 F Cflat Ch1 (k.Y * M * N)
    hL1 hxpos rfl hE0def hCf3 (hstart _) (hx3 x hx3') hP
  have hMaj' : ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) :=
    le_trans hMB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
      (Real.rpow_nonneg hLpos.le _))
  calc ‖QXi X k ν M N ξ α β‖
      = ‖(QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β) +
          QMaj X k (Real.log x) A0 ν M N ξ α β‖ := by rw [sub_add_cancel]
    _ ≤ ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ +
          ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖ := norm_add_le _ _
    _ ≤ max Ch1 0 * (k.Y * M * N) * (3 * Real.log x ^ (-F)) +
          max Ch2 0 * (k.Y * M * N) * Real.log x ^ (-F) := add_le_add (le_trans hHB hBr) hMaj'
    _ = (3 * max Ch1 0 + max Ch2 0) * (k.Y * M * N) * Real.log x ^ (-F) := by ring
end QBound857
end
section
namespace PartUnity851
noncomputable def phi (t : ℝ) : ℝ := Real.smoothTransition (t - 1)
noncomputable def eta (t : ℝ) : ℝ := phi t - phi (t / 2)
noncomputable def psi : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))
set_option maxHeartbeats 2400000 in
theorem phi_low {t : ℝ} (ht : t ≤ 1) : phi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
set_option maxHeartbeats 2400000 in
theorem phi_high {t : ℝ} (ht : 2 ≤ t) : phi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
set_option maxHeartbeats 2400000 in
theorem eta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) phi :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hp.sub (hp.comp (contDiff_id.div_const 2))
set_option maxHeartbeats 2400000 in
theorem eta_support (t : ℝ) (ht : t < 1 ∨ 4 < t) : eta t = 0 := by
  rcases ht with ht | ht
  · rw [eta, phi_low ht.le, phi_low (by linarith)]
    simp
  · rw [eta, phi_high (by linarith), phi_high (by linarith)]
    simp
set_option maxHeartbeats 2400000 in
theorem eta_bound (t : ℝ) : |eta t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (t-1)
  have h2 := Real.smoothTransition.le_one (t-1)
  have h3 := Real.smoothTransition.nonneg (t/2-1)
  have h4 := Real.smoothTransition.le_one (t/2-1)
  rw [eta, phi, phi, abs_le]
  constructor <;> linarith
set_option maxHeartbeats 2400000 in
theorem telescope (n : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = phi t - phi (t/(2:ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, eta, pow_succ]
    have h : t / (2:ℝ)^n / 2 = t / ((2:ℝ)^n * 2) := by ring
    rw [h]
    ring
set_option maxHeartbeats 2400000 in
theorem partition (n : ℕ) (t : ℝ) (ht : 2 ≤ t) (htn : t ≤ (2:ℝ)^n) :
    ∑ j ∈ Finset.range n, eta (t / (2 : ℝ)^j) = 1 := by
  rw [telescope, phi_high ht, phi_low ((div_le_one (by positivity)).2 htn)]
  norm_num
set_option maxHeartbeats 2400000 in
theorem psi_smooth : ContDiff ℝ (⊤ : ℕ∞) psi := ContDiffBump.contDiff _
set_option maxHeartbeats 2400000 in
theorem psi_compact : HasCompactSupport psi := ContDiffBump.hasCompactSupport _
set_option maxHeartbeats 2400000 in
theorem psi_one (t : ℝ) (ht : |t| ≤ 4) : psi t = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq] using ht
set_option maxHeartbeats 2400000 in
theorem psi_bound (t : ℝ) : |psi t| ≤ 1 := by
  unfold psi
  rw [abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _
set_option maxHeartbeats 2400000 in
theorem psi_support (t : ℝ) (ht : (5:ℝ) < |t|) : psi t = 0 := by
  apply ContDiffBump.zero_of_le_dist
  simpa [Real.dist_eq] using ht.le
set_option maxHeartbeats 2400000 in
theorem partUnity : ∃ eta0 psi0 : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) eta0 ∧
    (∀ t : ℝ, (t < 1 ∨ 4 < t) → eta0 t = 0) ∧
    (∀ t : ℝ, |eta0 t| ≤ 1) ∧
    (∀ n : ℕ, ∀ t : ℝ, 2 ≤ t → t ≤ (2:ℝ)^n →
      ∑ j ∈ Finset.range n, eta0 (t / (2:ℝ)^j) = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) psi0 ∧ HasCompactSupport psi0 ∧
    (∀ t : ℝ, |psi0 t| ≤ 1) ∧
    (∀ t : ℝ, 5 < |t| → psi0 t = 0) ∧
    (∀ t : ℝ, |t| ≤ 4 → psi0 t = 1) :=
  ⟨eta, psi, eta_smooth, eta_support, eta_bound, partition,
    psi_smooth, psi_compact, psi_bound, psi_support, psi_one⟩
end PartUnity851
end
section
namespace EngineAsm.Gate863
set_option maxHeartbeats 2400000 in
theorem eta_nonneg (t : ℝ) : 0 ≤ PartUnity851.eta t := by
  by_cases ht : t < 1
  · rw [PartUnity851.eta_support t (Or.inl ht)]
  · have ht1 : 1 ≤ t := le_of_not_gt ht
    have hm := Real.smoothTransition.monotone
      (show t / 2 - 1 ≤ t - 1 by linarith)
    exact sub_nonneg.mpr hm
set_option maxHeartbeats 2400000 in
theorem eta_compact : HasCompactSupport PartUnity851.eta := by
  refine HasCompactSupport.intro (K := Set.Icc (1 : ℝ) 4) isCompact_Icc ?_
  intro t ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  exact PartUnity851.eta_support t ht
set_option maxHeartbeats 2400000 in
theorem partUnity : EngineAsm.Plan.PartUnity :=
  ⟨PartUnity851.eta, PartUnity851.psi, 1, 1, 5,
    one_pos, one_pos, by norm_num,
    PartUnity851.eta_smooth, eta_compact, PartUnity851.eta_support,
    fun t => ⟨eta_nonneg t, PartUnity851.eta_bound t⟩,
    PartUnity851.partition, PartUnity851.psi_smooth, PartUnity851.psi_compact,
    PartUnity851.psi_bound, PartUnity851.psi_support, PartUnity851.psi_one⟩
end EngineAsm.Gate863
end
section
namespace AuditEA
set_option maxHeartbeats 2400000 in
theorem n39 : EngineAsm.Plan.PartUnity := EngineAsm.Gate863.partUnity
set_option maxHeartbeats 2400000 in
theorem n45 : EngineAsm.Plan.AdmBasic := EngineAsm.Gate863.admBasic
set_option maxHeartbeats 2400000 in
theorem n48 : EngineAsm.Plan.ScaleFit := EngineAsm.Audit860.scaleFit
set_option maxHeartbeats 2400000 in
theorem n49 : EngineAsm.Plan.DyadicSplit := EngineAsm.Audit860.dyadicSplit
set_option maxHeartbeats 2400000 in
theorem n50 : EngineAsm.Plan.CauchyStep := Cauchy852.cauchyStep
set_option maxHeartbeats 2400000 in
theorem n58 : EngineAsm.Plan.QBound := QBound857.qBound
set_option maxHeartbeats 2400000 in
theorem n59 : EngineAsm.Plan.Assembly := EngineAsm.AssemblyProof866.assembly
set_option maxHeartbeats 2400000 in
theorem n36 : EngineAsm.EngAsm := EngAsmRoot869.engAsm n39 n45 n48 n49 n50 n58 n59
end AuditEA
end
section
namespace Band
noncomputable def Vsum (c w : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p
def VsumPins : Prop :=
  (∀ c w : ℝ, Vsum c w =
      ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p) ∧
  (∀ c w : ℝ, ∀ p : ℕ,
      p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
        p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {3, 5, 7}) ∧
  (∀ c w : ℝ, c = 2 → w = Real.log 5 →
      (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
        {7, 11, 13, 17, 19, 23}) ∧
  Vsum 2 (Real.log 5) ≠ 0 ∧
  Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 ∧
  Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 ∧
  (∀ c w : ℝ, c * w ≤ w → Vsum c w = 0) ∧
  (∀ c w : ℝ, 0 ≤ Vsum c w) ∧
  Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7
end Band
end
section
namespace MertensV1
def V1Bound : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w
def V1Controls : Prop :=
  (¬ ∃ v0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, v0 ≤ Band.Vsum 2 w) ∧
  (¬ ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum 1 w)
def V1 : Prop := Band.VsumPins ∧ V1Controls ∧ V1Bound
end MertensV1
end
section
namespace MertensV1
set_option maxHeartbeats 2400000 in
theorem controls_of_pins (h : Band.VsumPins) : V1Controls := by
  obtain ⟨-, -, -, -, -, -, -, hempty, -, -⟩ := h
  refine ⟨?_, ?_⟩
  · rintro ⟨v0, hv0, hall⟩
    have h0 : Band.Vsum 2 0 = 0 := hempty 2 0 (by norm_num)
    have := hall 0
    linarith
  · rintro ⟨v0, W0, hv0, hall⟩
    have h1 : Band.Vsum 1 W0 = 0 := hempty 1 W0 (by norm_num)
    have := hall W0 le_rfl
    linarith
end MertensV1
end
section
namespace V1Proto
open Real
set_option maxHeartbeats 2400000 in
lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring
set_option maxHeartbeats 2400000 in
lemma err_le (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log (4 * n + 1) + 2 * √(4 * n) * Real.log (4 * n) ≤ n * Real.log 2 := by
  have hn1 : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ 5 * n := by positivity
  set v : ℝ := (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hx0 _
  have hv4 : v ^ 4 = 5 * (n : ℝ) := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hlogx : Real.log (5 * n) ≤ 4 * v := by
    have h := Real.log_le_rpow_div hx0 (ε := ((4 : ℕ) : ℝ)⁻¹) (by norm_num)
    have h' : (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ = 4 * v := by
      rw [hv, div_inv_eq_mul]
      push_cast
      ring
    linarith
  have hv66 : (66 : ℝ) ≤ v := by
    by_contra h
    push Not at h
    have h4 : v ^ 4 < (66 : ℝ) ^ 4 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv4] at h4
    norm_num at h4
    linarith
  have hlog1 : Real.log (4 * n + 1) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log (4 * n) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3 : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  have hsq : √(4 * (n : ℝ)) ≤ v ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    norm_num
    linarith
  have hsq0 : 0 ≤ √(4 * (n : ℝ)) := Real.sqrt_nonneg _
  have hprod : 2 * √(4 * (n : ℝ)) * Real.log (4 * n) ≤ 2 * v ^ 2 * (4 * v) := by
    have := mul_le_mul hsq (hlog2.trans hlogx) hlog3 (by positivity)
    nlinarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hmain : 9 * v ^ 3 ≤ v ^ 4 * Real.log 2 / 5 := by
    have h1 : (66 : ℝ) * 0.6931471803 ≤ v * Real.log 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hv3
    nlinarith
  have hsmall : 4 * v ≤ v ^ 3 := by nlinarith
  have hn' : (n : ℝ) = v ^ 4 / 5 := by rw [hv4]; ring
  have hnl : (n : ℝ) * Real.log 2 = v ^ 4 * Real.log 2 / 5 := by rw [hn']; ring
  linarith [hlog1, hlogx, hprod, hmain, hsmall, hnl]
set_option maxHeartbeats 2400000 in
theorem cheb_diff (n : ℕ) (hn : 3794948 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n := by
  have h1 := Chebyshev.theta_ge (4 * n)
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
  have h3 := err_le n hn
  rw [log_four_eq] at h2
  push_cast at h1 ⊢
  nlinarith
end V1Proto
end
section
namespace V1Proto
open Real
set_option maxHeartbeats 2400000 in
lemma theta_sub_eq (n : ℕ) :
    Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n =
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 4 * n)]
  ring
set_option maxHeartbeats 2400000 in
lemma sum_log_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p ≤
      (4 * n * Real.log (4 * n)) *
        ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨_, hp4⟩, hprime⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hpn : (p : ℝ) ≤ 4 * n := by exact_mod_cast hp4
  rw [mul_one_div, le_div_iff₀ hp0]
  have hlogp : Real.log p ≤ Real.log (4 * n) := Real.log_le_log hp0 hpn
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  nlinarith
set_option maxHeartbeats 2400000 in
theorem interval_recip (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log 2 / 4 / Real.log (4 * n) ≤
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  have h1 := cheb_diff n hn
  rw [theta_sub_eq] at h1
  have h2 := sum_log_le n
  have hn0 : (0 : ℝ) < n := by
    have : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log (4 * n) := Real.log_pos (by linarith [show (3794948 : ℝ) ≤ n by exact_mod_cast hn])
  set S := ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p
  rw [div_div, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * Real.log 2 ≤ n * (S * (4 * Real.log (4 * n))) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn0
end V1Proto
end
section
namespace V1Proto
open Real
noncomputable def S (a b : ℕ) : ℝ := ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p
set_option maxHeartbeats 2400000 in
lemma S_nonneg (a b : ℕ) : 0 ≤ S a b :=
  Finset.sum_nonneg (fun p _ => by positivity)
set_option maxHeartbeats 2400000 in
lemma S_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b + S b c = S a c := by
  unfold S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ hab hbc
set_option maxHeartbeats 2400000 in
lemma S_mono_right {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b ≤ S a c := by
  rw [← S_add hab hbc]
  linarith [S_nonneg b c]
set_option maxHeartbeats 2400000 in
lemma S_self (a : ℕ) : S a a = 0 := by
  simp [S]
set_option maxHeartbeats 2400000 in
theorem chain (A K : ℕ) (hA : 3794948 ≤ A) (L : ℝ) (hL : Real.log ((A : ℝ) * 4 ^ K) ≤ L) :
    (K : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ K) := by
  have hA1 : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
  have key : ∀ j : ℕ, j ≤ K → (j : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [S_self]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hAj : A ≤ A * 4 ^ j := Nat.le_mul_of_pos_right A (by positivity)
      have hstep := interval_recip (A * 4 ^ j) (le_trans hA hAj)
      have heq : A * 4 ^ (j + 1) = 4 * (A * 4 ^ j) := by ring
      rw [heq, ← S_add hAj (by omega : A * 4 ^ j ≤ 4 * (A * 4 ^ j))]
      have hcast : ((A * 4 ^ j : ℕ) : ℝ) = (A : ℝ) * 4 ^ j := by push_cast; ring
      have hpos : (1 : ℝ) < 4 * ((A * 4 ^ j : ℕ) : ℝ) := by
        rw [hcast]
        have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hle : 4 * ((A * 4 ^ j : ℕ) : ℝ) ≤ (A : ℝ) * 4 ^ K := by
        rw [hcast]
        have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hj
        rw [pow_succ] at this
        nlinarith
      have hlog : Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤ L :=
        (Real.log_le_log (by linarith) hle).trans hL
      have hlogpos : 0 < Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) := Real.log_pos hpos
      have hdiv : Real.log 2 / 4 / L ≤ Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlog
      have hS : Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤
          S (A * 4 ^ j) (4 * (A * 4 ^ j)) := hstep
      push_cast
      linarith
  exact key K le_rfl
end V1Proto
end
section
namespace V1Proto
open Real
set_option maxHeartbeats 2400000 in
lemma band_eq (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto
set_option maxHeartbeats 2400000 in
lemma exp16 : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith
set_option maxHeartbeats 2400000 in
theorem v1_explicit (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ Band.Vsum c w := by
  rw [Band.Vsum, band_eq c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith
set_option maxHeartbeats 2400000 in
theorem v1 : MertensV1.V1Bound := by
  intro c hc
  exact ⟨1 / 32, 16, by norm_num, fun w hw => v1_explicit c hc w hw⟩
end V1Proto
end
section
namespace MertensV1
set_option maxHeartbeats 2400000 in
theorem v1_root (h : Band.VsumPins) : MertensV1.V1 :=
  ⟨h, controls_of_pins h, V1Proto.v1⟩
end MertensV1
end
section
noncomputable section
namespace MertensV3
def primeLogSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)
def primePowerLogSum (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)
def CorePins : Prop :=
  (∀ x : ℝ, primeLogSum x =
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) ∧
  (∀ x : ℝ, primePowerLogSum x =
    ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ∧
  Real.log (0 : ℝ) = 0 ∧
  Real.log (1 : ℝ) = 0 ∧
  (1 : ℝ) / 0 = 0 ∧
  ⌊(0 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ)⌋₊ = 1 ∧
  (∀ x : ℝ, x ≤ 0 → ⌊x⌋₊ = 0) ∧
  (∀ x : ℝ, x < 2 → primeLogSum x = 0 ∧ primePowerLogSum x = 0) ∧
  ArithmeticFunction.vonMangoldt 0 = 0 ∧
  ArithmeticFunction.vonMangoldt 1 = 0 ∧
  ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 4 = Real.log 2 ∧
  ArithmeticFunction.vonMangoldt 6 = 0 ∧
  primeLogSum 2 = Real.log 2 / 2 ∧
  primePowerLogSum 2 = Real.log 2 / 2 ∧
  primeLogSum 4 = Real.log 2 / 2 + Real.log 3 / 3 ∧
  primePowerLogSum 4 = 3 * Real.log 2 / 4 + Real.log 3 / 3 ∧
  Real.log (Nat.factorial 0 : ℝ) = 0 ∧
  Real.log (Nat.factorial 0 : ℝ) / (0 : ℝ) = 0
end MertensV3
end
end
section
namespace MertensV3
def V3 : Prop :=
  Band.VsumPins ∧ CorePins ∧
  ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps →
    ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps
end MertensV3
end
section
namespace MertensV3
def First : Prop :=
  CorePins ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |primeLogSum x - Real.log x| ≤ C
end MertensV3
end
section
namespace MertensV3
def PartialSummation : Prop :=
  Band.VsumPins ∧ CorePins ∧
  (First → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ C / w)
end MertensV3
end
section
namespace MertensV3
set_option maxHeartbeats 2400000 in
theorem root382 (hfirst : First) (htransfer : PartialSummation) : V3 := by
  refine ⟨htransfer.1, hfirst.1, ?_⟩
  intro c hc eps heps
  obtain ⟨C, hC, hbound⟩ := htransfer.2.2 hfirst
  refine ⟨max (Real.log 2) (C / eps), ?_⟩
  intro w hw
  have hwlog : Real.log 2 ≤ w := (le_max_left _ _).trans hw
  have hwpos : 0 < w := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hwlog
  have hquot : C / eps ≤ w := (le_max_right _ _).trans hw
  have hCw : C ≤ eps * w := by
    have h := (div_le_iff₀ heps).mp hquot
    nlinarith
  exact (hbound c (le_of_lt hc) w hwlog).trans ((div_le_iff₀ hwpos).mpr hCw)
end MertensV3
end
section
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
namespace EngAsmCheck
set_option maxHeartbeats 2400000 in
theorem vin_of
    (h1 : ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w)
    (h3 : ∀ c : ℝ, 1 < c → ∀ eps : ℝ, 0 < eps → ∃ W0 : ℝ, ∀ w : ℝ, W0 ≤ w →
      |Band.Vsum c w - Real.log c| ≤ eps) : EngineAsm.VIn := by
  intro c hc
  obtain ⟨v0, W0, hv0, hV⟩ := h1 c hc
  obtain ⟨W1, hV3⟩ := h3 c (by linarith) 1 one_pos
  refine ⟨v0, Real.log c + 1, max W0 W1, hv0, fun X i hband hw => ?_⟩
  have hVb : Vb X i = Band.Vsum c (X.w i) := by
    show ∑ p ∈ (X.band i).filter Nat.Prime, (1 : ℝ) / p = _
    rw [hband, Band.Vsum]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hVb]
  refine ⟨hV _ (le_trans (le_max_left _ _) hw), ?_⟩
  have := (abs_le.mp (hV3 _ (le_trans (le_max_right _ _) hw))).2
  linarith
end EngAsmCheck
end
section
namespace MertensV3
open Finset
set_option maxHeartbeats 2400000 in
lemma not_isPrimePow_six : ¬ IsPrimePow (6 : ℕ) := by
  intro h
  have h23 : Nat.Coprime 2 3 := by norm_num
  have := (h23.isPrimePow_dvd_mul h).1 (by norm_num)
  omega
set_option maxHeartbeats 2400000 in
lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)]
  norm_num
set_option maxHeartbeats 2400000 in
lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num
set_option maxHeartbeats 2400000 in
lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), vonMangoldt_two]
set_option maxHeartbeats 2400000 in
theorem corePins : CorePins := by
  refine ⟨fun _ => rfl, fun _ => rfl, Real.log_zero, Real.log_one, div_zero 1,
    Nat.floor_zero, Nat.floor_one, fun _ hx => Nat.floor_of_nonpos hx, ?_,
    ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, vonMangoldt_four,
    ArithmeticFunction.vonMangoldt_eq_zero_iff.2 not_isPrimePow_six, ?_, ?_, ?_, ?_, ?_,
    div_zero _⟩
  ·
    intro x hx
    have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
    obtain h0 | h1 : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1 := by omega
    · simp [primeLogSum, primePowerLogSum, h0, Nat.primesLE_zero]
    · simp [primeLogSum, primePowerLogSum, h1, Nat.primesLE_one]
  ·
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  ·
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two]
    norm_num
  ·
    simp only [primeLogSum, Nat.floor_ofNat, Nat.primesLE_eq_filter_range, Finset.sum_filter,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  ·
    rw [primePowerLogSum, Nat.floor_ofNat, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_two,
      vonMangoldt_three, vonMangoldt_four]
    push_cast
    ring
  ·
    simp
end MertensV3
end
section
noncomputable section
namespace MertensV3
def primeCorrection (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n,
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
def CorrectionPins : Prop :=
  CorePins ∧
  (∀ n : ℕ, primeCorrection n =
    ∑ p ∈ Nat.primesLE n,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ∧
  primeCorrection 0 = 0 ∧
  primeCorrection 1 = 0 ∧
  primeCorrection 2 = Real.log 2 / 2 ∧
  primeCorrection 4 = Real.log 2 / 2 + Real.log 3 / 6 ∧
  (∀ n : ℕ, ∀ p ∈ Nat.primesLE n,
    0 < (p : ℝ) * ((p : ℝ) - 1))
end MertensV3
end
end
section
namespace MertensV3
set_option maxHeartbeats 2400000 in
theorem correctionPins_of (hcore : CorePins) : CorrectionPins := by
  refine ⟨hcore, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [primeCorrection]
  · simp [primeCorrection]
  · have h : Nat.primesLE 2 = {2} := by decide
    norm_num [primeCorrection, h]
  · have h : Nat.primesLE 4 = {2, 3} := by decide
    norm_num [primeCorrection, h]
  · intro n p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact mul_pos (by linarith) (by linarith)
end MertensV3
end
section
namespace MertensV3
def CorrectionBound : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    0 ≤ primeCorrection n ∧ primeCorrection n ≤ 2
end MertensV3
end
section
namespace MertensV3
open Finset
set_option maxHeartbeats 2400000 in
lemma telescope_step (a : ℝ) (ha : 1 ≤ a) :
    Real.log (a + 1) / ((a + 1) * (a + 1 - 1)) ≤
      (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hd : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + 1) / a by positivity)
    rw [Real.log_div ha1.ne' ha0.ne'] at h
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith
  have hd' : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd ha0.le
    rwa [mul_one_div_cancel ha0.ne'] at h
  have hd0 : 0 ≤ Real.log (a + 1) - Real.log a := by
    have := Real.log_le_log ha0 (by linarith : a ≤ a + 1)
    linarith
  have e : (Real.log a + 2) / a - (Real.log (a + 1) + 2) / (a + 1)
      - Real.log (a + 1) / ((a + 1) * (a + 1 - 1))
      = (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) := by
    have : a + 1 - 1 = a := by ring
    rw [this]
    field_simp
    ring
  have hnum : 0 ≤ 2 - (a + 1) * (Real.log (a + 1) - Real.log a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hd0]
  have : 0 ≤ (2 - (a + 1) * (Real.log (a + 1) - Real.log a)) / (a * (a + 1)) :=
    div_nonneg hnum (by positivity)
  linarith
set_option maxHeartbeats 2400000 in
lemma primeCorrection_succ_le (n : ℕ) :
    primeCorrection (n + 1) ≤ primeCorrection n +
      Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
  have hterm : 0 ≤ Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    apply div_nonneg (Real.log_nonneg (by linarith))
    have : (n : ℝ) + 1 - 1 = n := by ring
    rw [this]
    positivity
  unfold primeCorrection
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.range_add_one,
    Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    push_cast
    linarith
  · linarith
set_option maxHeartbeats 2400000 in
lemma primeCorrection_add_g_le (n : ℕ) (hn : 1 ≤ n) :
    primeCorrection n + (Real.log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [primeCorrection, Nat.primesLE_one]
  | succ m hm ih =>
    have h1 := primeCorrection_succ_le m
    have h2 := telescope_step (m : ℝ) (by exact_mod_cast hm)
    push_cast
    linarith
set_option maxHeartbeats 2400000 in
theorem correctionBound_of (h16 : CorrectionPins) : CorrectionBound := by
  refine ⟨h16, fun n => ⟨?_, ?_⟩⟩
  · unfold primeCorrection
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [primeCorrection, Nat.primesLE_zero]
    · have h := primeCorrection_add_g_le n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hg : 0 ≤ (Real.log n + 2) / n :=
        div_nonneg (by linarith [Real.log_nonneg hn']) (by linarith)
      linarith
end MertensV3
end
section
namespace MertensV3
def FactorialBounds : Prop :=
  CorePins ∧ ∀ n : ℕ, 1 ≤ n →
    |Real.log (Nat.factorial n : ℝ) / (n : ℝ) - Real.log (n : ℝ)| ≤ 1
end MertensV3
end
section
namespace MertensV3
set_option maxHeartbeats 2400000 in
theorem factorialBounds_of (h3 : CorePins) : FactorialBounds := by
  refine ⟨h3, fun n hn => ?_⟩
  have ha : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hU : Real.log (Nat.factorial n : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)
  have hL : (n : ℝ) * Real.log n - Real.log (Nat.factorial n : ℝ) ≤ n := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) ha.le n
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h'
    exact h'
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le]
  constructor <;> linarith
end MertensV3
end
section
namespace MertensV3
def LegendreComparison : Prop :=
  CorrectionPins ∧ ∀ n : ℕ,
    (n : ℝ) * primeLogSum (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * primeLogSum (n : ℝ) + (n : ℝ) * primeCorrection n
end MertensV3
end
section
namespace MertensV3
set_option maxHeartbeats 2400000 in
theorem first_of (h7 : FactorialBounds) (h17 : LegendreComparison) (h19 : CorrectionBound) :
    First := by
  refine ⟨h7.1, 4, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hA : primeLogSum x = primeLogSum (⌊x⌋₊ : ℝ) := by
    simp only [primeLogSum, Nat.floor_natCast]
  rw [hA]
  set n := ⌊x⌋₊ with hn
  have ha : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hLo, hUp⟩ := h17.2 n
  have hF := h7.2 n (by omega)
  have hT := (h19.2 n).2
  have hθ := Chebyshev.theta_le_log4_mul_x ha.le
  have e : Real.log (Nat.factorial n : ℝ) / n - Real.log n
      = (Real.log (Nat.factorial n : ℝ) - n * Real.log n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos ha, div_le_one ha, abs_le] at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hupper : (n : ℝ) * (primeLogSum n - Real.log n) ≤ (n : ℝ) * (1 + Real.log 4) := by
    nlinarith
  have hlower : (n : ℝ) * (-3) ≤ (n : ℝ) * (primeLogSum n - Real.log n) := by
    nlinarith
  have hU' : primeLogSum n - Real.log n ≤ 1 + Real.log 4 := le_of_mul_le_mul_left hupper ha
  have hL' : -3 ≤ primeLogSum n - Real.log n := le_of_mul_le_mul_left hlower ha
  have hlog1 : Real.log n ≤ Real.log x := Real.log_le_log ha hnx
  have hlog2 : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]
  constructor <;> linarith
end MertensV3
end
section
open Finset
namespace MertensV3
set_option maxHeartbeats 2400000 in
lemma exponent_lower (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hterm : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem)
  have hdiv : n < (n / p + 1) * p := by
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (n : ℝ) < ((n / p : ℕ) + 1 : ℝ) * p := by exact_mod_cast hdiv
  have hr' : (n : ℝ) / p < (n / p : ℕ) + 1 := (div_lt_iff₀ hpR).2 hr
  have ht : ((n / p : ℕ) : ℝ) ≤ n.factorial.factorization p := by exact_mod_cast hterm
  linarith
set_option maxHeartbeats 2400000 in
lemma exponent_upper (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  calc
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hp n
    _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]
end MertensV3
end
section
open Finset
namespace MertensV3
set_option maxHeartbeats 2400000 in
lemma log_factorial_primes (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have hf := Nat.mem_primeFactors.mp (show p ∈ n.factorial.primeFactors from hp)
    exact Nat.mem_primesLE.mpr ⟨hf.1.dvd_factorial.mp hf.2.1, hf.1⟩
  · intro p hp
    simp
set_option maxHeartbeats 2400000 in
lemma correction_split (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
      (n : ℝ) * (Real.log p / p) +
        (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp
  <;> ring
set_option maxHeartbeats 2400000 in
theorem legendreComparison_of (hcorr : CorrectionPins) : LegendreComparison := by
  refine ⟨hcorr, fun n => ?_⟩
  have hsum := log_factorial_primes n
  have ha : primeLogSum (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / p := by
    simp [primeLogSum]
  have ht : Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log n
  constructor
  · rw [ha, ht, hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := mul_le_mul_of_nonneg_right (exponent_lower n p hprime) hlog
    convert! h using 1 <;> ring
  · rw [hsum, ha, primeCorrection, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (n.factorial.factorization p : ℝ) * Real.log p ≤
          (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
        mul_le_mul_of_nonneg_right (exponent_upper n p hprime) hlog
      _ = _ := correction_split n p hprime
end MertensV3
end
section
open Real MeasureTheory Finset
namespace MertensV3.Transfer
noncomputable def cM (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0
set_option maxHeartbeats 2400000 in
theorem primeLogSum_eq_sum_Icc (x : ℝ) :
    MertensV3.primeLogSum x = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, cM k := by
  unfold MertensV3.primeLogSum cM
  rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
set_option maxHeartbeats 2400000 in
theorem vsum_eq_abel_lhs (c w : ℝ) :
    Band.Vsum c w =
      ∑ k ∈ Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊, (Real.log k)⁻¹ * cM k := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hset : (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
      = (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
      Nat.floor_lt ha]
    tauto
  unfold Band.Vsum
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold cM
  split_ifs with hp
  · have hk : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
    have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · simp
set_option maxHeartbeats 2400000 in
theorem abel_band (c w : ℝ) (hc : 1 ≤ c) (hw : 0 < w) :
    Band.Vsum c w = (c * w)⁻¹ * MertensV3.primeLogSum (Real.exp (c * w))
        - w⁻¹ * MertensV3.primeLogSum (Real.exp w)
        + ∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
            t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 : ℝ) < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have hdiff : ∀ t ∈ Set.Icc (Real.exp w) (Real.exp (c * w)),
      DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t := by
    intro t ht
    have := ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hint : IntegrableOn (deriv (fun x => (Real.log x)⁻¹))
      (Set.Icc (Real.exp w) (Real.exp (c * w))) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have key := sum_mul_eq_sub_sub_integral_mul cM (f := fun x => (Real.log x)⁻¹) ha hab hdiff hint
  simp only [Real.deriv_inv_log, Real.log_exp] at key
  rw [vsum_eq_abel_lhs, key, primeLogSum_eq_sum_Icc, primeLogSum_eq_sum_Icc]
  have hneg : (∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        -t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k)
      = -∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cM k := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext t
    ring
  simp only [primeLogSum_eq_sum_Icc]
  rw [hneg]
  ring
end MertensV3.Transfer
end
section
open Real MeasureTheory Finset
namespace MertensV3.Transfer
set_option maxHeartbeats 2400000 in
theorem bound_core (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (a b c w : ℝ) (ha2 : 2 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hlogA : Real.log a = w) (hlogB : Real.log b = c * w) :
    |(c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
        - Real.log c| ≤ 2 * C0 / w := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hcw0 : 0 < c * w := mul_pos hc0 hw0
  have hg_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have hh_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop
  have hg_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Ioc a b) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Ioc a b) :=
    hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgA_int : IntegrableOn
      (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) (Set.Ioc a b) := by
    have := integrableOn_mul_sum_Icc cM (m := 0) (by linarith) hg_cont.integrableOn_Icc
    simp only [← primeLogSum_eq_sum_Icc] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  have hE1 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t = Real.log c := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log ha1 hb1, hlogA, hlogB,
      Real.log_mul hc0.ne' hw0.ne']
    ring
  have hE2 : ∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 = w⁻¹ - (c * w)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab, integral_inv_div_log_sq ha1 hb1, hlogA, hlogB]
  have hI : |(∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
      - Real.log c| ≤ C0 * (w⁻¹ - (c * w)⁻¹) := by
    rw [← hE1, ← MeasureTheory.integral_sub hgA_int hh_int, ← hE2,
      ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.const_mul hg_int C0)
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have heq : t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t - t⁻¹ / Real.log t
        = t⁻¹ / Real.log t ^ 2 * (MertensV3.primeLogSum t - Real.log t) := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm C0]
    exact mul_le_mul_of_nonneg_left (hF t ht2) (by positivity)
  have hX : |(c * w)⁻¹ * (MertensV3.primeLogSum b - c * w)| ≤ (c * w)⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcw0)]
    have := hF b (by linarith)
    rw [hlogB] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hcw0).le
  have hY : |w⁻¹ * (MertensV3.primeLogSum a - w)| ≤ w⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    have := hF a ha2
    rw [hlogA] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hw0).le
  have hdecomp : (c * w)⁻¹ * MertensV3.primeLogSum b - w⁻¹ * MertensV3.primeLogSum a
        + (∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t) - Real.log c
      = (c * w)⁻¹ * (MertensV3.primeLogSum b - c * w) - w⁻¹ * (MertensV3.primeLogSum a - w)
        + ((∫ t in Set.Ioc a b, t⁻¹ / Real.log t ^ 2 * MertensV3.primeLogSum t)
          - Real.log c) := by
    field_simp
    ring
  have htot : 2 * C0 / w = (c * w)⁻¹ * C0 + w⁻¹ * C0 + C0 * (w⁻¹ - (c * w)⁻¹) := by
    field_simp
    ring
  rw [hdecomp, htot]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hI' := abs_le.mp hI
  exact abs_le.mpr ⟨by linarith [hX'.1, hY'.2, hI'.1], by linarith [hX'.2, hY'.1, hI'.2]⟩
set_option maxHeartbeats 2400000 in
theorem band_bound (C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |MertensV3.primeLogSum x - Real.log x| ≤ C0)
    (c w : ℝ) (hc : 1 ≤ c) (hw : Real.log 2 ≤ w) :
    |Band.Vsum c w - Real.log c| ≤ 2 * C0 / w := by
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos one_lt_two) hw
  have ha2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abel_band c w hc hw0]
  exact bound_core C0 hF (Real.exp w) (Real.exp (c * w)) c w ha2 hab hc hw0
    (Real.log_exp w) (Real.log_exp (c * w))
end MertensV3.Transfer
end
section
namespace MertensV3.Transfer
set_option maxHeartbeats 2400000 in
theorem partialSummation (h3 : MertensV3.CorePins) (h5 : Band.VsumPins) :
    MertensV3.PartialSummation := by
  refine ⟨h5, h3, ?_⟩
  rintro ⟨_, C0, hC0, hF⟩
  exact ⟨2 * C0, by positivity, fun c hc w hw => band_bound C0 hF c w hc hw⟩
end MertensV3.Transfer
end
section
namespace Band
set_option maxHeartbeats 2400000 in
theorem mem_band (c w : ℝ) (p : ℕ) :
    p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) ↔
      p.Prime ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto
set_option maxHeartbeats 2400000 in
theorem pin2 : ∀ c w : ℝ, c = 2 → w = Real.log 7 / 2 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {3, 5, 7} := by
  rintro c w rfl rfl
  have h7 : Real.exp (2 * (Real.log 7 / 2)) = 7 := by
    rw [show (2 : ℝ) * (Real.log 7 / 2) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have he2 : Real.exp (Real.log 7 / 2) * Real.exp (Real.log 7 / 2) = 7 := by
    rw [← Real.exp_add, show Real.log 7 / 2 + Real.log 7 / 2 = Real.log 7 by ring,
      Real.exp_log (by norm_num)]
  have hepos : 0 < Real.exp (Real.log 7 / 2) := Real.exp_pos _
  have hlo : (2 : ℝ) < Real.exp (Real.log 7 / 2) := by nlinarith
  have hhi : Real.exp (Real.log 7 / 2) < 3 := by nlinarith
  ext p
  rw [mem_band, h7]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp7 : p ≤ 7 := by exact_mod_cast h2
    have hp3 : 3 ≤ p := by
      by_contra h
      push Not at h
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp h
      linarith
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
set_option maxHeartbeats 2400000 in
theorem pin3 : ∀ c w : ℝ, c = 2 → w = Real.log 5 →
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) = {7, 11, 13, 17, 19, 23} := by
  rintro c w rfl rfl
  have h5 : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have h25 : Real.exp (2 * Real.log 5) = 25 := by
    rw [two_mul, Real.exp_add, h5]; norm_num
  ext p
  rw [mem_band, h5, h25]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩
    have hp25 : p ≤ 25 := by exact_mod_cast h2
    have hp5 : 5 < p := by exact_mod_cast h1
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
set_option maxHeartbeats 2400000 in
theorem val_log7 : Vsum 2 (Real.log 7 / 2) = 1 / 3 + 1 / 5 + 1 / 7 := by
  rw [Vsum, pin2 2 (Real.log 7 / 2) rfl rfl]
  simp
  norm_num
set_option maxHeartbeats 2400000 in
theorem val_log5 :
    Vsum 2 (Real.log 5) = 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19 + 1 / 23 := by
  rw [Vsum, pin3 2 (Real.log 5) rfl rfl]
  simp
  norm_num
set_option maxHeartbeats 2400000 in
theorem nonvac : Vsum 2 (Real.log 5) ≠ 0 := by
  rw [val_log5]; norm_num
set_option maxHeartbeats 2400000 in
theorem empty_band (c w : ℝ) (h : c * w ≤ w) : Vsum c w = 0 := by
  rw [Vsum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_band] at hp
  obtain ⟨_, h1, h2⟩ := hp
  have : Real.exp (c * w) ≤ Real.exp w := Real.exp_le_exp.mpr h
  exfalso
  linarith
set_option maxHeartbeats 2400000 in
theorem nonneg (c w : ℝ) : 0 ≤ Vsum c w :=
  Finset.sum_nonneg (fun p _ => by positivity)
set_option maxHeartbeats 2400000 in
theorem val_neg : Vsum (-2) (-(Real.log 7 / 2)) = 1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 := by
  have h7 : Real.exp ((-2) * (-(Real.log 7 / 2))) = 7 := by
    rw [show (-2 : ℝ) * (-(Real.log 7 / 2)) = Real.log 7 by ring, Real.exp_log (by norm_num)]
  have hlt : Real.exp (-(Real.log 7 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 7)
    linarith
  have hset : (Finset.range (⌊Real.exp ((-2) * (-(Real.log 7 / 2)))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (-(Real.log 7 / 2)) < (p : ℝ)) = {2, 3, 5, 7} := by
    ext p
    rw [mem_band, h7]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hp7 : p ≤ 7 := by exact_mod_cast h2
      interval_cases p <;> revert hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
  rw [Vsum, hset]
  simp
  norm_num
set_option maxHeartbeats 2400000 in
theorem vsumPins : VsumPins :=
  ⟨fun _ _ => rfl, mem_band, pin2, pin3, nonvac, val_log7, val_log5, empty_band, nonneg, val_neg⟩
end Band
end
section
namespace AuditC2
set_option maxHeartbeats 2400000 in
theorem n59 : MertensV3.CorePins := MertensV3.corePins
set_option maxHeartbeats 2400000 in
theorem n63 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n59
set_option maxHeartbeats 2400000 in
theorem n65 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n59
set_option maxHeartbeats 2400000 in
theorem n68 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n65
set_option maxHeartbeats 2400000 in
theorem n69 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n65
set_option maxHeartbeats 2400000 in
theorem n61 : MertensV3.First := MertensV3.first_of n63 n68 n69
set_option maxHeartbeats 2400000 in
theorem n55 : Band.VsumPins := Band.vsumPins
set_option maxHeartbeats 2400000 in
theorem n70 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n59 n55
end AuditC2
end
section
namespace BNonVacProof
def onePosition : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]
def oneCompanion : Count.CompanionChoice onePosition where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]
end BNonVacProof
end

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_arxiv_2401_00270_R3_H3_R1.H2 := by
  intro hh z m
  have body : EngineHead.HBody := by
    intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    obtain ⟨C,x0,h⟩ := hh ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    exact ⟨C,x0,fun x hx X hX k => h x hx X.K X.J X.band X.w hX k.Y k.d0 k.η k.ψ1 k.cmp⟩
  have arc : ArcsAL.ArcL2Body := AuditAL.n10 z AuditArcs.s2body (AuditMS.n9 m) AuditMV.n4
  have maj : EngineAsm.MajBodyIn :=
    Eq.mp MajProbe.majBody (CheckMJ.maj CheckAR.arcIntFit (Eq.mpr AuditRecut.b9
      (CheckAR.arcInt CheckAL.mvmaj (CheckAR.arcL2B arc))) MajProbe.arcMeas)
  have vin := EngAsmCheck.vin_of (MertensV1.v1_root Band.vsumPins).2.2
    (MertensV3.root382 AuditC2.n61 AuditC2.n70).2.2
  have eng := AuditEA.n36 body maj vin
  intro c κ θ C D cX hc hk ht htk hC hD hx
  obtain ⟨K0,hK,F,hF⟩ := eng c κ θ C D cX hc hk ht htk hC hD hx
  refine ⟨K0,hK,F,fun G hg ν hn => ?_⟩
  obtain ⟨M,x₀,h⟩ := hF G hg ν hn
  exact ⟨M,x₀,fun x hxx K P w => h x hxx ⟨K,0,P,w,0,BNonVacProof.onePosition,BNonVacProof.oneCompanion⟩⟩
