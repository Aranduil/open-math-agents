import OMAReductions.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1
import Mathlib

/-!
-- Credit: @bigdegenenergy
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
-- Credit: @GusEllerm and @steven-khimba (Apache License 2.0 Belyi covering certificate and consecutive radical transfer)
Adapted under Apache License 2.0 for Erdos 382 part i right-hand square-hit step.
-/

-- === MOD: OAI.NumberTheory.ABC.Witt.Vec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
public structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R
namespace W
variable {p s : ℕ} {R S : Type*}
 theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
public def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩
public def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
public noncomputable def setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  Classical.choose (show ∃ _ : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y }, True from ⟨⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩)
public instance : CommRing (W p s R) := setup.val
public def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
public def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
public def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]
public def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
public def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
public def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
public def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
public def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0
@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]
@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Weight ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]
public def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m
public def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
public def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
public def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
public def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
public def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
public def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
public abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]
public def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val
public def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i
public def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i
public def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2
public def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)
public def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)
public def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)
public def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)
public def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]
public def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i
public def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
public def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)
variable (p) in
public def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap
public def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Certificate ===
section
section
namespace OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Witt MvPolynomial
public def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Scale ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Scale where
  S : ℝ
  hS : 10 ^ 10 ≤ S
  n : ℕ
  hn : 1 ≤ n
namespace Scale
variable (σ : Scale)
public def Cstar : ℝ := σ.S ^ 2
public def rho : ℝ := 1 / σ.S ^ 3
public def zeta : ℝ := 1 / σ.S
public def B : ℝ := σ.S ^ 200
public def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊
public def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta
public def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊
public def gamma : ℝ := 1 / σ.S ^ 3
public def a : ℝ := 1 / σ.S ^ 7
public def beta : ℝ := 1 / σ.S ^ 10
public def lam : ℝ := 1 / σ.S ^ 5
public def kappa : ℝ := σ.S ^ 11
public def cmask : ℝ := σ.S ^ 20
end Scale
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Seed ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Seed (σ : Scale) where
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  z : Fin σ.N → Axis → ℤ
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)
public instance inst_OAI_NumberTheory_ABC_Seed_axisFin_0 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → Fintype self.Axis := @OAI.NumberTheory.ABC.Seed.axisFin
public instance inst_OAI_NumberTheory_ABC_Seed_axisDec_1 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → DecidableEq self.Axis := @OAI.NumberTheory.ABC.Seed.axisDec
public instance inst_OAI_NumberTheory_ABC_Seed_axisNe_2 : ∀ {σ : OAI.NumberTheory.ABC.Scale} (self : OAI.NumberTheory.ABC.Seed σ), Nonempty self.Axis := @OAI.NumberTheory.ABC.Seed.axisNe
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
public class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public abbrev Light (f : P → ℝ) : Prop := System.light f
public def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
public class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
public structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
public structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
public structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
public def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
public def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
public def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
public def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
public def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
public def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
public def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
public def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
public def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
public def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
public def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Minima ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
public def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
public def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
public structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NF ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K : Type u} [Field K] [NumberField K]
public instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport
@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl
@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl
theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl
theorem light_place (f : Place K → ℝ) :
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl
variable {V : Type v}
public def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}
theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl
public structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x
variable [AddCommGroup V] [Module K V]
public abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)
variable (K)
public def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})
public def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K
theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..
theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)
variable {K}
public def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)
public class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)
public class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.ABC.Probes ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField
open OAI.NumberTheory.Transcendence.Arith
public structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  Row : Type
  Col : Type
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_rowFin_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowFin
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_colFin_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colFin
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_altFin_2 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altFin
public instance inst_LPD_rowDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowDec
public instance inst_LPD_colDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colDec
public instance inst_LPD_altDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altDec
public instance inst_LPD_rowNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowNe
public instance inst_LPD_colNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colNe
public instance inst_LPD_altNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altNe
variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}
public def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)
public def LooseProbeData.restrict (d : LooseProbeData K σ L) (f : L' → L) : LooseProbeData K σ L' where
  h i := d.h (f i)
  h_pos i := d.h_pos (f i)
  probe i := d.probe (f i)
  upper i := d.upper (f i)
  disjoint i := d.disjoint (f i)
  __ := d
public structure LooseProbeData.Wins (d : LooseProbeData K σ) (i : Fin σ.N) : Prop where
  sep : ∀ j, j < i → σ.separation * d.h j ≤ d.h i
  saving : d.Saves i
public structure ProbeData (K : Type) [Field K] [NumberField K] (σ : Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j, i < j → σ.separation * h i ≤ h j
  saving : ∀ i, toLooseProbeData.Saves i
theorem ProbeData.wins (d : ProbeData K σ) (i : Fin σ.N) : d.Wins i where
  sep j := d.h_sep j i
  saving := d.saving i
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Obstruction ===
section
section
namespace OAI.NumberTheory.ABC
open NumberField Filter
public def Seed.Certified {σ : Scale} (seed : Seed σ) {K : Type} [Field K] [NumberField K]
    (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* ZMod p) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => (seed.z i x : Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (seed.s - 1))
      (σ.rho * T * (p : ℝ) ^ (seed.s - 1))
public def Seed.GivesProbes {σ : Scale} (seed : Seed σ) (K : Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * seed.H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
          seed.Certified T d red
public def FiniteObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    ¬ seed.GivesProbes K
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)
variable {S S' X Y Z I K : Type}
namespace Layout
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩
public def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩
public def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩
public def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
public def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩
public abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
public abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
public abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
public abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)
variable (L : Layout S X) (M : Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial
@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl
public def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y
public def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
public def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
public abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl
theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl
open Classical
public def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X : Type}
public def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2
public structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_finE_0 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → Fintype self.E := @OAI.NumberTheory.Transcendence.Tensor.Wires.finE
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_finA_1 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → (i : self.E) → Fintype (self.alphabet i) := @OAI.NumberTheory.Transcendence.Tensor.Wires.finA
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_nonempty_2 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) (i : self.E), Nonempty (self.alphabet i) := @OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty
namespace Wires
variable (W : Wires S)
public abbrev Index := ∀ i, W.alphabet i × W.alphabet i
public def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i
public def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker
public abbrev lg := Real.logb 2
public structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ
namespace Levels
variable (p : Levels)
public def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
public def γ : ℝ := p.G / lg p.k
public def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
public def R : ℝ := 10^6 * p.P * p.A / p.η
public structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100
end Levels
public def ht (γ : ℝ) := Real.sqrt (γ + γ^2)
public inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype
open Site
public def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]
public abbrev Label := { I : Finset Site // 2 ≤ I.card }
public abbrev Leg (I : Label) := { s // s ∈ I.val }
scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))
public def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ
public structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ
namespace Shape
variable {p : Levels} (s : Shape p)
public abbrev Symbol (I : Label) := Fin (s.alphabet I)
public abbrev Entry := ∀ I, Leg I → s.Symbol I
public abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val
public def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩
public def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0
public def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
public def baseline : ℝ := lg s.N + lg s.M + lg p.J
public structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price
public abbrev State (i) := Fin (s.state i)
public abbrev Mid := Fin s.middle
public abbrev Out (i) := Fin (s.memOut i)
public abbrev In (i) := Fin (s.memIn i)
public abbrev Row (i) := s.State i × s.Out i
public abbrev Col (i) := s.Mid × s.In i
public abbrev StatePair := ∀ i, s.State i
public abbrev Memory := ∀ i, s.Out i × s.In i
public abbrev Seam := s.StatePair × s.Memory
public abbrev Route := s.Seam × (Bool → Fin p.J)
public def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J
public def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)
public abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
public abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R
section
variable {R : Type} [CommSemiring R]
public def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)
public def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)
public def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t
end
public structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D
public abbrev Cell.N (c : Cell) := Bool → Fin c.n
public abbrev Cell.U (c : Cell) := Bool → Fin c.r
public abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D
public structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R
public def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)
public structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N
public def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z
public def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f
public structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_SensorTwo_Shape_Family_finite_0 : ∀ {p : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Levels} {s : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape p} {E : Type} [inst : Field E] (self : s.Family E), Finite self.Param := @OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Family.finite
namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)
public def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)
public def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d
public def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family
public structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ
public def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose
public def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))
public def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)
public def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)
variable {E : Type} [Field E]
public def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2
public def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))
public def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))
variable [NumberField E]
public def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))
public def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))
end Shape
public def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
public def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0
public structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y
public def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
public def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
public def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
public structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
public instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
public abbrev Index := ↥l.S → Fin l.size
public def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
public def tensor : l.Index → ℤ :=
  shared _ _ _
public def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
public structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
public abbrev Index := ∀ i, (t.label i).Index
public def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
public def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
public def cost : ℝ := ∑ i, (t.label i).cost
public def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact if_pos ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
public def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
public def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
public def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
public def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
public def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
public structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
public structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
public def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
public abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
public def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
public structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField
variable {K : Type} [Field K] [NumberField K]
namespace Price
public def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)
public def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)
end Price
variable {A : Type} [Field A]
namespace ColdPrice
public structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T
public def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T
public def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i
end ColdPrice
public def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ABC.HeightPrice.Spec ===
section
section
namespace OAI.NumberTheory.ABC.HeightPrice
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Real
variable {K : Type} [Field K] [NumberField K]
public def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)
public def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)
end OAI.NumberTheory.ABC.HeightPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Profile ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
public abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
public structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
public def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
public def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
public def overhead (s : Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
public abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
public abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
public def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
public def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
public def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine if_neg ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
public def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (if_pos
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
public def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
public def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
public def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
public def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Score.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical
variable {S X Y : Type}
public def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))
public abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)
namespace IsScore
open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}
theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _
theorem zero (L : Layout S X) : IsScore L 0 := const L 0
theorem of_at {a : S} (h : L.At a s) : IsScore L s :=
  (h.then_apply ofAdd).pure
theorem atom (a : S) (s : X → ℝ) : IsScore (Layout.atom a X) s :=
  of_at (Layout.at_atom a s)
theorem congr (hs : IsScore L s) {t} (h : ∀ x, s x = t x) : IsScore L t :=
  funext h ▸ hs
theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht
theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)
theorem neg (hs : IsScore L s) : IsScore L (fun x => -s x) :=
  (hs.mul (-1)).congr (fun _ => neg_one_mul _)
theorem sub (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x - t x) :=
  (hs.add ht.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)
theorem finset_sum {I : Type*} {B : Finset I} {t : I → X → ℝ}
    (h : ∀ i ∈ B, IsScore L (t i)) :
    IsScore L (fun x => ∑ i ∈ B, t i x) :=
  (Layout.pure_prod h).congr fun _ => by simp
theorem sum {I : Type*} [Fintype I] {t : I → X → ℝ}
    (h : ∀ i, IsScore L (t i)) :
    IsScore L (fun x => ∑ i, t i x) :=
  finset_sum (fun i _ => h i)
theorem pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f) :
    IsScore M (fun y => s (f y)) :=
  Layout.Pure.pull (T := fun x => ofAdd (s x)) hs hf
theorem prod (hs : IsScore L s) {t} (ht : IsScore M t) :
    IsScore (L.prod M) (fun z => s z.1 + t z.2) :=
  Layout.Pure.tmul hs ht
theorem pi {I : Type} [Fintype I] {A : I → Type} {D : ∀ i, Layout S (A i)}
    {u : ∀ i, A i → ℝ} (h : ∀ i, IsScore (D i) (u i)) :
    IsScore (Layout.pi D) (fun x => ∑ i, u i (x i)) :=
  sum fun i => (h i).pull (Layout.local_eval D i)
theorem pow (hs : IsScore L s) (n : ℕ) : IsScore (L.pow n) (total s n) :=
  pi fun _ => hs
theorem map (hs : IsScore L s) {S' : Type} (f : S → S') : IsScore (L.map f) s :=
  Layout.Pure.map hs f
theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)
end IsScore
public def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c
public def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)
public def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}
public def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}
lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)
lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))
lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]
lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h
lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩
lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h
lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le
lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩
lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h
variable (v L T s)
lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le
lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb
lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩
lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)
lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]
lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))
lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)
@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])
variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)
@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩
lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)
variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}
lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])
lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩
lemma rate_equiv (v : Profile)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    rate v M U t = rate v L T s := by
  unfold rate Bid
  congr 1
  ext r
  refine and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    Hit.equiv_iff (Equiv.piCongrRight fun _ => e) (fun _ _ _ h i => he _ (h i)) ?_ ?_
  · simp [hU]
  · simp [total, ht]
lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm
lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k
open Filter Topology
lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩
section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}
lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)
lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)
end Product
lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)
section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))
end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical
variable {S X Y : Type}
public structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1
public noncomputable instance [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _
public abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)
variable {n : ℕ}
public def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2
variable {L : Layout S X}
lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]
lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom
variable [Finite X]
lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)
public def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0
theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)
public def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q
lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (if_neg h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)
section
variable {K : Type} [CommSemiring K]
theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]
public def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q
theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _
lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)
lemma piece_ne {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) (i : Fin n) :
    T (x i) ≠ 0 := by
  have h : tpow T n x ≠ 0 := left_ne_zero_of_mul hx
  intro e
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) e)
end
variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}
lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)
lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩
theorem rate_le_iff_sector_map (hs : IsScore L s) (hb : 0 ≤ b) (f : S → Plane) :
    rate v (L.map f) T s ≤ b ↔
    ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n :=
  ⟨fun h n _ q => (piece_le_map v hs f q T).trans
    (pow_le_pow_left₀ (rate_nonneg ..) h n), rate_le_of_sector hs hb⟩
variable {A : Layout Plane X}
lemma piece_le (v : Profile) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v A T s ^ n := by
  simpa using piece_le_map v hs id q T
theorem rate_le_iff_sector (hs : IsScore A s) (hb : 0 ≤ b) :
    rate v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  simpa using rate_le_iff_sector_map (v := v) (T := T) hs hb id
theorem fee_le_iff_sector_map (hs : IsScore L s) (hT : T ≠ 0)
    (f : S → Plane) :
    fee v (L.map f) T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      Real.log (v.ρ ((L.map f).pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT, rate_le_iff_sector_map hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, v.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · have hp : 0 < v.ρ ((L.map f).pow n) (piece q T) :=
      zero_lt_one.trans_le (v.one_le _ h)
    rw [imp_iff_right h, ← Real.exp_nat_mul, ← Real.log_le_log_iff (by positivity)
      (Real.exp_pos _), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
theorem fee_le_iff_sector (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      Real.log (v.ρ (A.pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  simpa using fee_le_iff_sector_map (v := v) (b := b) hs hT id
public def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T
lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]
@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]
omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm
theorem Conic.fee_joint (hv : Conic v) (hs : IsScore L s) {t} (ht : IsScore L t)
    (T : X → ℂ) (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee v (L.map fun i => a • p i + b • q i) T (fun x => a * s x + b * t x) ≤
      a * fee v (L.map p) T s + b * fee v (L.map q) T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector_map ((hs.mul a).add (ht.mul b)) hz]
  intro n hn k hk
  have h1 := (fee_le_iff_sector_map (v := v) hs hz p).mp le_rfl n hn k hk
  have h2 := (fee_le_iff_sector_map (v := v) ht hz q).mp le_rfl n hn k hk
  have h3 := hv (L.pow n) (piece k T) p q ha hb
  simp only [Layout.pow, Layout.map_pi] at h3
  rw [logρ_eq] at h1 h2 ⊢
  unfold total at h1 h2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Layout.pow] at h1 h2 ⊢
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination a * h1 + b * h2 + Real.log 2 * h3
lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]
lemma Conic.fee_smul_le (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) ≤
      a * fee v (L.map p) T s := by
  simpa using hv.fee_joint hs hs T p p ha (le_refl 0)
theorem Conic.fee_smul (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) =
      a * fee v (L.map p) T s := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using! (fee_plain v (L.map fun _ => 0) T).trans (logρ_const ..)
  refine le_antisymm (hv.fee_smul_le hs T p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
  simpa [ha.ne'] using hv.fee_smul_le (hs.mul a) T (fun i => a • p i) (inv_nonneg.mpr ha.le)
theorem Conic.fee_translate (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) (z : Plane) :
    fee v (L.map fun i => p i + z) T s = fee v (L.map p) T s := by
  have h (q : S → Plane) (w : Plane) :
      fee v (L.map fun i => q i + w) T s ≤ fee v (L.map q) T s := by
    simpa [fee_plain, logρ_const] using
      hv.fee_joint hs (IsScore.zero L) T q (fun _ => w) zero_le_one zero_le_one
  refine le_antisymm (h p z) ?_
  simpa using h (fun i => p i + z) (-z)
theorem Conic.log_smul (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    v.log (L.map fun i => a • p i) T = a * v.log (L.map p) T := by
  have h := hv.fee_smul (IsScore.zero L) T p ha
  rw [show (fun x : X => a * (0 : X → ℝ) x) = 0 by ext; simp,
    fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h, mul_div_assoc]
theorem Conic.log_translate (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) (z : Plane) :
    v.log (L.map fun i => p i + z) T = v.log (L.map p) T := by
  have h := hv.fee_translate (IsScore.zero L) T p z
  rw [fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h]
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
section
variable {X Y : Type}
public def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖
public def vec {R : Type*} (M : Matrix X Y R) (p : X × Y) := M p.1 p.2
public def Op [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : Y → ℂ, eu (M *ᵥ u) ≤ b * eu u
end
public structure Thermal (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  pos {X} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  smul {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    ρ L (c • x) = ‖c‖ ^ t * ρ L x
  continuous {X} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : Op M b) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, ρ L (x i) ^ (width s + t)⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : Profile.Block s L x) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) :
    ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, ρ L (x i) ^ (width s + t/2)⁻¹
variable {t : ℝ}
public structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_ThermalPrice_Coord_fin_0 : ∀ (self : OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Coord), Finite self.X := @OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Coord.fin
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_ThermalPrice_Coord_ne_1 : ∀ (self : OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Coord), Nonempty self.X := @OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Coord.ne
public def Thermal.eval (P : Thermal t) (c : Coord) : ℝ := P.ρ c.layout c.val
public instance : TopologicalSpace (Thermal t) :=
  TopologicalSpace.induced Thermal.eval inferInstance
public def Thermal.log (P : Thermal t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) := Real.log (P.ρ L x)
public structure ProfileBound (P : Thermal t) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Move ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
public def ice {X : Type} (v : Profile) (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  Real.log (v.ρ L x)
public def reward (t g : ℝ) : ℝ :=
  (t / 2 - 4 * g) * Real.log 2 - t ^ 2 * Real.log 2 ^ 2 / (2 * g)
public def Move {X : Type} (t : ℝ) (L L' : Layout Plane X) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d a b : I → Plane) (A B : I → X → Bool),
    (∀ i, d i ≠ 0 ∧ L.At (a i) (A i) ∧ L.At (b i) (B i)) ∧
    (∀ s x y, L.rel s x y →
      (∀ i, a i + d i = s → A i x = A i y) →
      (∀ i, b i - d i = s → B i x = B i y) →
      L'.rel s x y) ∧
    r ≤ ∑ i, reward t ‖d i‖
namespace Move
lemma refl {X : Type} (t : ℝ) (L : Layout Plane X) : Move t L L 0 :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, fun _ _ _ h _ _ => h, by simp⟩
lemma pi {t : ℝ} {J : Type} [Fintype J] {X : J → Type}
    {L L' : ∀ j, Layout Plane (X j)} {r : J → ℝ}
    (h : ∀ j, Move t (L j) (L' j) (r j)) :
    Move t (Layout.pi L) (Layout.pi L') (∑ j, r j) := by
  choose I inst d a b A B h using h
  refine ⟨(j : J) × I j, inferInstance,
    (fun i => d i.1 i.2), (fun i => a i.1 i.2), (fun i => b i.1 i.2),
    (fun i x => A i.1 i.2 (x i.1)), (fun i x => B i.1 i.2 (x i.1)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d0,ha,hb⟩ := (h i.1).1 i.2
    exact ⟨d0, fun _ _ he => ha _ _ (he i.1), fun _ _ he => hb _ _ (he i.1)⟩
  · intro s x y he ha hb j
    exact (h j).2.1 s _ _ (he j) (fun i => ha ⟨j,i⟩) (fun i => hb ⟨j,i⟩)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => (h j).2.2
lemma pow {X : Type} {t : ℝ} {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (n : ℕ) :
    Move t (L.pow n) (L'.pow n) (n*r) := by
  simpa using pi (fun _ : Fin n => h)
end Move
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
open scoped BigOperators
public def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)
public def Height (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (T : X → K), T ≠ 0 →
    (∀ i, IsIntegral ℤ (T i)) →
    ∀ (a : (K →+* ℂ) → ℝ) (b δ : ℝ), 0 < δ →
      ∑ σ, (a σ + b) < 0 →
      ¬ ∀ᶠ n : ℕ in atTop,
        let Cheap (E : (Fin n → X) → K) :=
          v.ρ (L.pow n) (K.subtype ∘ (tpow T n - E))
            ≤ Real.exp (n * (ice v L (K.subtype ∘ T) - δ))
        (∀ σ : K →+* ℂ, ∃ E, Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n * a σ)) ∧
          (∃ E, Cheap E ∧ DyadicNormBound E (Real.exp (n * b)))
public def Stable (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ) (z : Plane),
    v.ρ (L.map (z + ·)) x = v.ρ L x
public def Bridge (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {t r : ℝ}, 0 < t → Move t L L' r →
    ∀ T : X → K, T ≠ 0 → (∀ i, IsIntegral ℤ (T i)) →
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * ice v L' (K.subtype ∘ T) - ice v L (K.subtype ∘ T) + r ≤
        (∑ σ : K →+* ℂ, (P σ).log L (σ ∘ T)) / Fintype.card (K →+* ℂ)
public def BridgeBound : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∀ (v : Profile), v.Tight → Stable v → Height K v → Bridge K v
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction ===
section
public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Tensor.Flat
public def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

namespace OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction →
    OAI.NumberTheory.ABC.HeightPrice.HasPrice

def H3 : Prop :=
  OAI.NumberTheory.ABC.HeightPrice.HasPrice → OAI.NumberTheory.ABC.FiniteObstruction

def H4 : Prop :=
  OAI.NumberTheory.ABC.FiniteObstruction →
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (∏ m ∈ Finset.Ico n (n + k), m) ^ (2 * (j + 1)) ≤
        (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ (2 * (j + 1)) *
          n ^ (2 * (j + 1) + 1)

section

private lemma mul_thirty_two_le_two_pow (m : ℕ) : 32 * m ≤ 2 ^ (6 + m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 6 + (m + 1) = (6 + m) + 1 by omega, pow_succ]
    have h6 : 64 ≤ 2 ^ (6 + m) := by
      calc 64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ (6 + m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma local_factor_le {x : ℕ} (hx : 0 < x) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ^ 2 ∣ x) :
    (∏ r ∈ x.primeFactors, r) * (∏ q ∈ S, q) ≤ x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hsub : S ⊆ x.primeFactors := by
    intro q hq
    obtain ⟨hp, hdvd⟩ := hS q hq
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self q (by decide : 2 ≠ 0)).trans hdvd, hx0⟩
  have hfilt : x.primeFactors.filter (· ∈ S) = S := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  calc
    (∏ r ∈ x.primeFactors, r) * (∏ q ∈ S, q)
      = (∏ r ∈ x.primeFactors, r) * (∏ r ∈ x.primeFactors.filter (· ∈ S), r) := by
          rw [hfilt]
    _ = (∏ r ∈ x.primeFactors, r) * (∏ r ∈ x.primeFactors, if r ∈ S then r else 1) := by
          rw [Finset.prod_filter]
    _ = ∏ r ∈ x.primeFactors, (r * if r ∈ S then r else 1) := by
          rw [Finset.prod_mul_distrib]
    _ ≤ ∏ r ∈ x.primeFactors, r ^ (x.factorization r) := by
          apply Finset.prod_le_prod'
          intro r hr
          obtain ⟨hpr, hrdvd, _⟩ := Nat.mem_primeFactors.mp hr
          by_cases hrs : r ∈ S
          · rw [if_pos hrs, ← pow_two]
            have h2 : 2 ≤ x.factorization r :=
              (hpr.pow_dvd_iff_le_factorization hx0).mp (hS r hrs).2
            exact Nat.pow_le_pow_right hpr.pos h2
          · rw [if_neg hrs, mul_one]
            have h1 : 1 ≤ x.factorization r := hpr.factorization_pos_of_dvd hx0 hrdvd
            exact (pow_one r).symm.le.trans (Nat.pow_le_pow_right hpr.pos h1)
    _ = x := Nat.prod_factorization_pow_eq_self hx0

private lemma subwindow_card_le {u k h m p n : ℕ}
    (hk : 4 ≤ h) (hu_pos : 0 < u) (hu_top : u < h ^ (m + 1)) (hm : 4 ≤ m)
    (hwin : (∏ x ∈ Ico u (u + k), x) ^ 2 ≤
      (∏ x ∈ Ico u (u + k), ∏ r ∈ x.primeFactors, r) ^ 2 * u ^ 3)
    (Ri : Finset ℕ)
    (hRi : ∀ q ∈ Ri, q ∈ Nat.primesLE p ∧ h < q ∧ n % q ^ 2 < h ∧ n - n % q ^ 2 ∈ Ico u (u + k)) :
    Ri.card ≤ 2 * m := by
  let I := Ico u (u + k)
  let S : ℕ → Finset ℕ := fun x => Ri.filter (fun q => q ^ 2 ∣ x)
  have hQ_pos : 0 < ∏ x ∈ I, ∏ r ∈ x.primeFactors, r := by
    apply Finset.prod_pos
    intro x _
    apply Finset.prod_pos
    intro r hr
    exact (Nat.prime_of_mem_primeFactors hr).pos
  have hprod_I :
      (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) * (∏ x ∈ I, ∏ q ∈ S x, q) ≤ ∏ x ∈ I, x := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hu_pos (mem_Ico.mp hx).1
    apply local_factor_le hx_pos
    intro q hq
    obtain ⟨hqRi, hqdvd⟩ := mem_filter.mp hq
    exact ⟨(Nat.mem_primesLE.mp (hRi q hqRi).1).2, hqdvd⟩
  let g : ℕ → Σ _ : ℕ, ℕ := fun q => ⟨n - n % q ^ 2, q⟩
  have hginj : ∀ q₁ ∈ Ri, ∀ q₂ ∈ Ri, g q₁ = g q₂ → q₁ = q₂ := by
    intro q₁ _ q₂ _ hgeq
    exact congrArg (fun z : Σ _ : ℕ, ℕ => z.2) hgeq
  have hgsub : Ri.image g ⊆ I.sigma S := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨_, _, _, hmemI⟩ := hRi q hq
    refine mem_sigma.mpr ⟨hmemI, mem_filter.mpr ⟨hq, ?_⟩⟩
    have hdiv_eq := Nat.mod_add_div n (q ^ 2)
    have hrem_lt : n % q ^ 2 < n := by
      have hmem := mem_Ico.mp hmemI
      omega
    dsimp only [g]
    refine ⟨n / q ^ 2, ?_⟩
    omega
  have hsigma_le : ∏ q ∈ Ri, q ≤ ∏ x ∈ I, ∏ q ∈ S x, q := by
    have himg : ∏ q ∈ Ri, q = ∏ z ∈ Ri.image g, z.2 :=
      (Finset.prod_image (f := fun z : Σ _ : ℕ, ℕ => z.2) hginj).symm
    have hsig : (∏ x ∈ I, ∏ q ∈ S x, q) = ∏ z ∈ I.sigma S, z.2 :=
      (Finset.prod_sigma I S (fun z => z.2)).symm
    rw [himg, hsig]
    apply Finset.prod_le_prod_of_subset_of_one_le' hgsub
    intro z hz _
    have hqRi : z.2 ∈ Ri := (mem_filter.mp (mem_sigma.mp hz).2).1
    exact (Nat.mem_primesLE.mp (hRi z.2 hqRi).1).2.one_le
  have hpow_le_Ri : h ^ Ri.card ≤ ∏ q ∈ Ri, q := by
    calc h ^ Ri.card = ∏ _q ∈ Ri, h := (Finset.prod_const h).symm
      _ ≤ ∏ q ∈ Ri, q := Finset.prod_le_prod' (fun q hq => (hRi q hq).2.1.le)
  have hcomb : (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) * h ^ Ri.card ≤ ∏ x ∈ I, x :=
    (Nat.mul_le_mul_left _ (hpow_le_Ri.trans hsigma_le)).trans hprod_I
  have hsq :
      (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) ^ 2 * h ^ (2 * Ri.card) ≤
        (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) ^ 2 * u ^ 3 := by
    calc
      (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) ^ 2 * h ^ (2 * Ri.card)
        = ((∏ x ∈ I, ∏ r ∈ x.primeFactors, r) * h ^ Ri.card) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm 2 Ri.card]
      _ ≤ (∏ x ∈ I, x) ^ 2 := Nat.pow_le_pow_left hcomb 2
      _ ≤ (∏ x ∈ I, ∏ r ∈ x.primeFactors, r) ^ 2 * u ^ 3 := hwin
  have hh_le_u3 : h ^ (2 * Ri.card) ≤ u ^ 3 :=
    Nat.le_of_mul_le_mul_left hsq (pow_pos hQ_pos 2)
  have hu3_lt : u ^ 3 < h ^ (3 * m + 3) := by
    calc u ^ 3 < (h ^ (m + 1)) ^ 3 := Nat.pow_lt_pow_left hu_top (by decide : 3 ≠ 0)
      _ = h ^ (3 * m + 3) := by rw [← pow_mul]; ring_nf
  have hexp_lt : 2 * Ri.card < 3 * m + 3 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < h)).mp (hh_le_u3.trans_lt hu3_lt)
  omega

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  have hw := h4 (h3 (h2 h1))
  intro m hm
  let w : ℕ := 6 + m
  let k : ℕ := 2 ^ w
  have hk_pos : 1 ≤ k := Nat.one_le_pow w 2 (by decide)
  obtain ⟨N, _, hN⟩ := hw k hk_pos 0
  refine ⟨max N (k ^ m), ?_⟩
  intro a ha _ t h p n _ hpow _ _
  have hkm_lt : k ^ m < h ^ m := lt_of_le_of_lt ((le_max_right N (k ^ m)).trans ha) hpow
  have hk_lt_h : k < h := by
    by_contra! hle
    exact hkm_lt.not_ge (Nat.pow_le_pow_left hle m)
  have hw_lt_t : w < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk_lt_h
  let L : ℕ := 2 ^ (t - w)
  have hLk : L * k = h := by
    dsimp only [L, k, h]
    rw [← pow_add, Nat.sub_add_cancel hw_lt_t.le]
  have hh_ge4 : 4 ≤ h := by
    have : 4 ≤ k := by
      dsimp only [k, w]
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (6 + m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let R := (Nat.primesLE p).filter (fun q => h < q ∧ n % q ^ 2 < h)
  let Rsub : ℕ → Finset ℕ := fun i =>
    R.filter (fun q => n - n % q ^ 2 ∈ Ico (a + 1 + i * k) (a + 1 + i * k + k))
  have hcover : R ⊆ (range L).biUnion Rsub := by
    intro q hq
    obtain ⟨_, _, hrem⟩ := mem_filter.mp hq
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by positivity)
    have hlo : a + 1 ≤ n - n % q ^ 2 :=
      (fun (x y r : ℕ) (hr : r < y) => show x + 1 ≤ x + y - r by omega) a h (n % q ^ 2) hrem
    have hhi : n - n % q ^ 2 < a + 1 + L * k :=
      hLk.symm ▸ (fun (x y r : ℕ) => show x + y - r < x + 1 + y by omega) a h (n % q ^ 2)
    let d := (n - n % q ^ 2) - (a + 1)
    let i := d / k
    have hd_lt : d < L * k :=
      (fun (x z M : ℕ) (h1 : x ≤ z) (h2 : z < x + M) => show z - x < M by omega)
        (a + 1) (n - n % q ^ 2) (L * k) hlo hhi
    have hi_lt : i < L := (Nat.div_lt_iff_lt_mul hk0).mpr hd_lt
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi_lt, mem_filter.mpr ⟨hq, ?_⟩⟩
    have hdiv : d % k + i * k = d := by
      dsimp only [i]
      rw [mul_comm _ k]
      exact Nat.mod_add_div d k
    have hrem_k : d % k < k := Nat.mod_lt d hk0
    have hd_eq : a + 1 + d = n - n % q ^ 2 := Nat.add_sub_of_le hlo
    refine mem_Ico.mpr ⟨?_, ?_⟩
    · calc a + 1 + i * k ≤ a + 1 + (d % k + i * k) :=
          Nat.add_le_add_left (Nat.le_add_left (i * k) (d % k)) (a + 1)
        _ = a + 1 + d := by rw [hdiv]
        _ = n - n % q ^ 2 := hd_eq
    · calc n - n % q ^ 2 = a + 1 + d := hd_eq.symm
        _ = a + 1 + (d % k + i * k) := by rw [hdiv]
        _ = a + 1 + i * k + d % k := by ring
        _ < a + 1 + i * k + k := Nat.add_lt_add_left hrem_k (a + 1 + i * k)
  have hcard_sum : R.card ≤ ∑ i ∈ range L, (Rsub i).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hbound_each : ∀ i ∈ range L, (Rsub i).card ≤ 2 * m := by
    intro i hi
    have hi_lt : i < L := mem_range.mp hi
    let u := a + 1 + i * k
    have hu_ge_N : N ≤ u := by
      have : N ≤ a := (le_max_left N (k ^ m)).trans ha
      omega
    have hu_pos : 0 < u := by omega
    have hik_lt : i * k < h := by
      have : (i + 1) * k ≤ L * k := Nat.mul_le_mul_right k hi_lt
      rw [hLk, add_mul, one_mul] at this
      omega
    have hu_top : u < h ^ (m + 1) := by
      have h2_le_h : 2 ≤ h := by omega
      calc u = a + 1 + i * k := rfl
        _ ≤ (h ^ m - 1) + 1 + (h - 1) := by omega
        _ = h ^ m + h - 1 := by omega
        _ < h ^ m + h ^ m := by
            have : h < h ^ m := by
              calc h = h ^ 1 := (pow_one h).symm
                _ < h ^ m := Nat.pow_lt_pow_right (by omega : 1 < h) (by omega : 1 < m)
            omega
        _ = 2 * h ^ m := by ring
        _ ≤ h * h ^ m := Nat.mul_le_mul_right (h ^ m) h2_le_h
        _ = h ^ (m + 1) := by rw [← pow_succ']
    have hwin := hN u hu_ge_N
    simp only [Nat.zero_add, mul_one] at hwin
    apply subwindow_card_le hh_ge4 hu_pos hu_top hm hwin (Rsub i)
    intro q hq
    obtain ⟨hqR, hqI⟩ := mem_filter.mp hq
    obtain ⟨hqP, hqh, hqrem⟩ := mem_filter.mp hqR
    exact ⟨hqP, hqh, hqrem, hqI⟩
  have hcard_le : R.card ≤ L * (2 * m) := by
    calc R.card ≤ ∑ i ∈ range L, (Rsub i).card := hcard_sum
      _ ≤ ∑ _i ∈ range L, (2 * m) := Finset.sum_le_sum hbound_each
      _ = L * (2 * m) := by simp
  calc
    16 * R.card ≤ 16 * (L * (2 * m)) := Nat.mul_le_mul_left 16 hcard_le
    _ = L * (32 * m) := by ring
    _ ≤ L * k := Nat.mul_le_mul_left L (mul_thirty_two_le_two_pow m)
    _ = h := hLk

end OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1_H1_R1_H2_R1
