import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Zero
public def coarse (n : ℕ) := (2 * 3 ^ 5) ^ n * 2 + 1
public def slots (n k Q : ℕ) : ℕ :=
  3 ^ (20 + 4 * k * ((2*Q+1) * coarse n))
public def tests (n b E : ℕ) := b * (n * (E + 1) ^ n + 1)
public def dilation (n E : ℕ) := (E + 1) * (n * (10*E + 2)) + 1
public def number (n b E : ℕ) :=
  slots n (10*E) (tests n b E * dilation n E ^ n)
public def buffer (E m : ℕ) := 2*(E + (m+1)) + m^3
public def unitScale (n E m : ℕ) := n * (10*E + 2) * buffer E m
public def exceptionalDegree (n b E : ℕ) :=
  (rise n)^[number n b E] (unitScale n E (number n b E))
open Primrec in
lemma primrec_exceptionalDegree {X : Type} [Primcodable X] {n b e : X → ℕ}
    (hn : Primrec n) (hb : Primrec b) (he : Primrec e) :
    Primrec (fun x => exceptionalDegree (n x) (b x) (e x)) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  let m x := number (n x) (b x) (e x)
  have k := nat_mul.comp (.const 10) he
  have g := nat_mul.comp hn (nat_add.comp k (.const 2))
  have L := nat_add.comp (nat_mul.comp (nat_add.comp he (.const 1)) g) (.const 1)
  have H := nat_mul.comp hb (nat_add.comp
    (nat_mul.comp hn (pow.comp (nat_add.comp he (.const 1)) hn)) (.const 1))
  have q := nat_mul.comp H (pow.comp L hn)
  have c := nat_add.comp (nat_mul.comp (pow.comp (.const (2 * 3^5)) hn) (.const 2)) (.const 1)
  have hm : Primrec m :=
    pow.comp (.const 3) (nat_add.comp (.const 20) (nat_mul.comp (nat_mul.comp (.const 4) k)
      (nat_mul.comp (nat_add.comp (nat_mul.comp (.const 2) q) (.const 1)) c)))
  have hT : Primrec (fun x => unitScale (n x) (e x) (m x)) :=
    nat_mul.comp g (nat_add.comp
      (nat_mul.comp (.const 2) (nat_add.comp he (nat_add.comp hm (.const 1))))
      (pow.comp hm (.const 3)))
  have hr : Primrec (fun y : X × ℕ => rise (n y.1) y.2) := by
    have j : Primrec jump := nat_mul.comp (nat_add.comp .id (.const 1)) .id
    exact nat_mul.comp (nat_mul.comp (.const 2) (nat_add.comp (hn.comp .fst) (.const 1)))
      ((hn.comp .fst).nat_iterate .snd (j.comp .snd).to₂)
  exact hm.nat_iterate hT hr.to₂
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.ABC.HeightBounds
section
section
namespace OAI.NumberTheory.ABC
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {K ι : Type*} [Field K] [NumberField K]
private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]
lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩
lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]
lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h
lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * height x) := by
  have hf := Set.finite_range (fun _ : Unit => x)
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [height, affineHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact Place.abv_le_exp_logHeight v hf ()
end OAI.NumberTheory.ABC
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Fintype (card)
variable {K α γ : Type} [Field K] [NumberField K]
public def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))
section
variable [Finite γ]
lemma hasMean_lam (a : γ → K) (i : γ) :
    HasMean (fun v => lam a v i) (projectiveHeight a) := by
  simpa only [sub_zero, lam, abv_place] using
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub (hasMean_log (a i))
lemma lam_nonneg {a : γ → K} (ha : ∀ i, a i ≠ 0) (v : Place K) (i : γ) :
    0 ≤ lam a v i :=
  sub_nonneg.mpr <| Real.log_le_log (v.abv.pos (ha i)) (v.le_abvMax (Set.finite_range a) i)
open Filter in
lemma light_lam (a : γ → K) (sel : Place K → γ) :
    Light (fun v => lam a v (sel v)) :=
  light_iff_eventually.mpr <|
    (eventually_all.mpr fun i => (hasMean_lam a i).light.eventually).mono fun v h => h (sel v)
lemma light_sum_lam [Fintype α] (a : γ → K) (sel : Place K → α → γ) :
    Light (fun v => ∑ i, lam a v (sel v i)) :=
  light_sum (f := fun i v => lam a v (sel v i)) fun i _ =>
    light_lam a (fun v => sel v i)
end
lemma hasMean_sum_lam [Fintype γ] (a : γ → K) :
    HasMean (fun v => ∑ i, lam a v i) (card γ * projectiveHeight a) := by
  simpa using hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a i)
lemma mean_sum_lam_le [Fintype γ] [Fintype α] {a : γ → K} (ha : ∀ i, a i ≠ 0)
    (sel : Place K → α → γ) :
    mean (fun v => ∑ i, lam a v (sel v i)) ≤
      card α * card γ * projectiveHeight a := by
  rw [mul_assoc]
  apply (light_sum_lam a sel).hasMean.le ((hasMean_sum_lam a).const_mul _)
  intro v
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => Finset.single_le_sum
    (f := lam a v) (fun i _ => lam_nonneg ha v i) (Finset.mem_univ _)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open NumberField IsDedekindDomain
variable {ι E : Type} [Field E] [NumberField E]
public def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E
open Classical in
public def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E
end OAI.NumberTheory.Vojta.Unbounded
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)
public def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E
public def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∃ C : ℝ,
  ∀ (a : γ → ℚ),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom ℚ)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place ℚ → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
public def pull (m : Matrix α α (W p s R)) :
    WP α s R →ₐ[R] WP α s R :=
  waeval <| (m.map (W.map C)).mulVec wx
public structure IsTarget [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : ∀ j, r j ≤ E)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))
end
open Filter
public def Avoids {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0
public def WittPolynomialBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
    let d := deg (Fintype.card α) (Fintype.card β)
    Computable d ∧ ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
          (M : β → (Matrix α α (W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (d E) ∧ Avoids E T₀ M ρ P
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Format
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
public structure ProbePlan {α β γ : Type} (idx : β → α → γ)
    (τ σ : Type) [Fintype τ] (E k : ℕ) where
  mult : τ → γ → ℕ
  mult_le : ∀ e j, mult e j ≤ E
  len : τ → ℕ
  len_pos : ∀ e, 0 < len e
  budget : ∀ j, ∑ e, mult e j * len e ≤ k
  g : τ → MvPolynomial σ ℤ
  deg : ∀ e, (g e).totalDegree ≤ len e
namespace ProbePlan
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)
public def a (j : γ) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.mult e j
public def val {R : Type*} [CommRing R] (z : σ → R) (j : γ) : R :=
  aeval z (F.a j)
lemma val_map {R S H : Type*} [CommRing R] [CommRing S]
    [FunLike H R S] [RingHomClass H R S] (f : H) (z : σ → R) (j : γ) :
    F.val (f ∘ z) j = f (F.val z j) :=
  (comp_aeval_apply z (f : R →+* S).toIntAlgHom (F.a j)).symm
variable [Fintype α]
public def mass (b : β) (e : τ) : ℕ :=
  ∑ i, F.mult e (idx b i)
public def quota (T : ℕ) (b : β) (e : τ) : ℕ :=
  ⌊(T : ℝ) * (((F.mass b e : ℝ) - 1) / Fintype.card α - F.mass b e / (E : ℝ))⌋₊
public def quota' (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota T b e - 2 * J
public def h (T J : ℕ) (b : β) : MvPolynomial σ ℤ :=
  ∏ e, F.g e ^ F.quota' T J b e
public def degH (T J : ℕ) (b : β) : ℕ :=
  ∑ e, F.quota' T J b e * F.len e
public def L (T J : ℕ) (b : β) : ℕ :=
  (k + 1) * T - F.degH T J b
public abbrev Row (T J : ℕ) : Type := Σ b : β, Mon σ (F.L T J b)
variable [DecidableEq β] {R : Type*} [CommRing R]
public def S (T J : ℕ) (z : σ → R) (b : β) :
    Matrix (F.Row T J) (Mon σ J) R :=
  .of fun i m =>
    if i.1 = b then coeff m.val (translate z
      (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
    else 0
lemma S_apply (T J : ℕ) (z : σ → R) (b : β)
    (i : F.Row T J) (m : Mon σ J) :
    F.S T J z b i m =
      if i.1 = b then coeff m.val (translate z
        (map (Int.castRingHom R) (F.h T J b) * monomial i.2.val 1))
      else 0 := rfl
lemma S_map (T J : ℕ) {S' : Type*} [CommRing S'] (f : R →+* S')
    (z : σ → R) (b : β) :
    (F.S T J z b).map f = F.S T J (f ∘ z) b := by
  ext i m
  simp only [Matrix.map_apply, S_apply]
  split
  · rw [← coeff_map, map_translate, map_mul, map_monomial, map_one, map_map,
      show f.comp (Int.castRingHom R) = Int.castRingHom S' from Subsingleton.elim ..]
  · exact map_zero f
end ProbePlan
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.BaseChange
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Real NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [DecidableEq β]
    {K : Type} [Field K] [NumberField K]
public structure HasSavings (T J : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  upper : ∀ b (v : Place K) i m,
    v.abv (F.S T J z b i m).val ≤ exp (arch v (3 * (T * H)))
  saving : ∃ f : Place K → ℝ, Light f ∧ mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
    ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ exp (f v)
variable {F} {T J : ℕ} {H : ℝ} {z : σ → 𝓞 K} {L : Type} [Field L] [NumberField L]
lemma HasSavings.map (h : F.HasSavings T J H z) (g : K →+* L) :
    F.HasSavings T J H (RingOfIntegers.mapRingHom g ∘ z) := by
  have he (b) (v : Place L) (i m) :
      v.abv (F.S T J (RingOfIntegers.mapRingHom g ∘ z) b i m).val =
        (v.comap g).abv (F.S T J z b i m).val := by
    rw [← S_map, v.abv_comap]
    rfl
  constructor
  · intro b v i m
    rw [he]
    have ha (x : ℝ) : arch (v.comap g) x = arch v x := by
      classical
      unfold arch
      exact if_congr (v.isInf_comap g) rfl rfl
    rw [← ha]
    exact h.upper b (v.comap g) i m
  · obtain ⟨f, fl, fm, fs⟩ := h.saving
    refine ⟨fun v => f (v.comap g), Place.hasFiniteSupport_comap g fl,
      (Place.weighted_comap g fl).trans_le fm, fun v => ?_⟩
    simpa only [he] using fs (v.comap g)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SizeBounds
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open Real Filter OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational.Probes
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Fintype β] [Fintype σ]
public structure Dimensions (T J growth : ℕ) (ratio : ℝ) : Prop where
  row : card (F.Row T J) ≤ T ^ growth
  col : card (Mon σ J) ≤ T ^ growth
  aspect : log (card (F.Row T J)) ≤ ratio + log (card (Mon σ J))
lemma dimensions [Nonempty β] {ρ : ℝ} (hp : 0 < ρ) (he : ρ ≤ 1) :
    ∃ (growth : ℕ) (ratio : ℝ), ∀ᶠ T : ℕ in atTop,
      F.Dimensions T ⌊ρ * T⌋₊ growth ratio := by
  obtain ⟨M, hM⟩ := exists_nat_ge (((k + 1 + 1 : ℕ) : ℝ) / ρ)
  have hm : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hM)
  let R := card β * M ^ card σ
  have hR : 0 < R := Nat.mul_pos (Fintype.card_pos) (pow_pos hm _)
  refine ⟨2 * card σ + 1, log R, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 2] with T hTR ht
  let J := ⌊ρ * T⌋₊
  have hJ : (k + 1) * T + 1 ≤ M * (J + 1) := by
    refine (show _ ≤ (k + 1 + 1) * T from by rw [add_mul (k+1) 1, one_mul]; omega).trans ?_
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul M, Nat.cast_add J, Nat.cast_one]
    linear_combination (T : ℝ) * ((div_le_iff₀ hp).mp hM)
      + (M : ℝ) * (Nat.lt_floor_add_one (ρ * T)).le
  have ratio : card (F.Row T J) ≤ R * card (Mon σ J) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : β, M ^ card σ * card (Mon σ J) :=
        Finset.sum_le_sum fun j _ =>
          compare_card _ hm ((Nat.add_le_add_right (Nat.sub_le ..) 1).trans hJ)
      _ = _ := by simp [R, mul_assoc]
  have rough : R * card (Mon σ J) ≤ T ^ (2 * card σ + 1) := by
    rw [pow_succ', pow_mul]
    refine Nat.mul_le_mul hTR ((Mon.card_le ..).trans (Nat.pow_le_pow_left ?_ _))
    have : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) he)
    nlinarith only [ht, this]
  constructor
  · exact ratio.trans rough
  · exact (Nat.le_mul_of_pos_left _ hR).trans rough
  · have : Nonempty (F.Row T J) := ⟨⟨Classical.ofNonempty, 0⟩⟩
    refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
    rw [Nat.cast_mul, log_mul (by positivity) (Nat.cast_pos.mpr Fintype.card_pos).ne']
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.ProbeSavings
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open NumberField Filter
open OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ K σ : Type} [Field K] [NumberField K]
public def Win [Fintype α] [Fintype γ] (idx : β → α → γ) (E : ℕ)
    (a : γ → K) : Prop :=
  ∃ sel : Place K → β,
    factor α γ E * projectiveHeight a + radical a <
    mean (fun v => ∑ i, lam a v (idx (sel v) i))
public def Modest (k : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop :=
  ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (2 * H / k)
public def SavingsBound : Prop :=
  ∀ (α β γ : Type)
    [Fintype α] [Nonempty α]
    [DecidableEq β]
    [Fintype γ] [Nonempty γ]
    (idx : β → α → γ) (E : ℕ) (ρ : ℝ),
  10 * card α ≤ E → 0 < ρ → ρ ≤ 1 / (10 * E : ℝ) →
  ∀ᶠ k : ℕ in atTop,
    ∃ (τ σ : Type) (_ : Fintype τ) (_ : DecidableEq τ)
      (_ : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
      (plans : Set (ProbePlan idx τ σ E k)), plans.Finite ∧
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
      C * fieldLoss K ≤ projectiveHeight a → (∀ j, a j ≠ 0) → Win idx E a →
      ∃ F ∈ plans, ∃ z : σ → 𝓞 K,
        (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧
        Modest k (projectiveHeight a) z ∧
        ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
open NumberField Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
public def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))
public def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red
public def NoList (σ : Scale) (s : ℕ) [NeZero s] (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃
      (f : 𝓞 ℚ →+* 𝓞 K) (y : Axis → 𝓞 ℚ),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace ℚ), v (y x : ℚ) ≤ Real.exp (2 * H i / k)) ∧
      C ≤ H i) →
    ¬ GivesProbes σ s z H
public def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s k Axis
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

-- OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith Filter Function Module
variable {K : Type} [Field K] [NumberField K]
section
lemma step_fin (v : FinPlace K) :
    step v.place = Real.log (v.resPrime.val : ℝ) / v.e := rfl
lemma step_eq_log (v : FinPlace K) :
    step v.place = Real.log v.step := by
  rw [step_fin, ← v.step_pow_e, Real.log_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast v.e_pos.ne')
lemma weight_mul_step (v : FinPlace K) :
    v.place.weight * step v.place =
      Real.log (v.asIdeal.absNorm : ℝ) / finrank ℚ K := by
  rw [Place.weight, step_eq_log, ← v.step_pow_deg, Real.log_pow]
  exact div_mul_eq_mul_div _ _ _
lemma step_fin_pos (v : FinPlace K) : 0 < step v.place := by
  rw [step_eq_log]
  exact Real.log_pos v.one_lt_step
lemma step_nonneg : ∀ v : Place K, 0 ≤ step v
  | .fin v => (step_fin_pos v).le
  | .inf _ => le_rfl
end
end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

-- OAI.NumberTheory.Vojta.Unbounded.LocalRadical
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith Classical in
public def OAI.NumberTheory.Vojta.Unbounded.localRad {ι E : Type} [Field E] [NumberField E]
    (a : ι → E) (v : Place E) : ℝ :=
  if ∀ i j, v.abv (a i) = v.abv (a j) then 0 else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v
end

-- OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
section
namespace OAI.NumberTheory.Vojta.Unbounded
open Filter Function OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith
variable {ι E : Type} [Field E] [NumberField E]
section
lemma tupleHeight_eq [Finite ι] (a : ι → E) : tupleHeight a = projectiveHeight a :=
  (projectiveHeight_eq (Set.finite_range a)).symm
lemma tupleHeight_nonneg [Finite ι] (a : ι → E) : 0 ≤ tupleHeight a := by
  rw [tupleHeight_eq]
  exact projectiveHeight_nonneg _
lemma tupleHeight_map {L : Type} [Field L] [NumberField L] [Finite ι]
    (j : E →+* L) (a : ι → E) : tupleHeight (fun i => j (a i)) = tupleHeight a := by
  rw [tupleHeight_eq, tupleHeight_eq, projectiveHeight_map]
lemma tupleHeight_smul [Finite ι] (a : ι → E) {t : E} (ht : t ≠ 0) :
    tupleHeight (t • a) = tupleHeight a := by
  simp only [tupleHeight, Height.logHeight_smul_eq_logHeight _ ht]
lemma localRad_nonneg (a : ι → E) (v : Place E) : 0 ≤ localRad a v := by
  unfold localRad
  split
  · exact le_rfl
  · exact step_nonneg _
lemma localRad_le (a : ι → E) (v : Place E) : localRad a v ≤ step v := by
  unfold localRad
  split
  · exact step_nonneg _
  · exact le_rfl
lemma localRad_inf (a : ι → E) (v : NumberField.InfinitePlace E) :
    localRad a (.inf v) = 0 := by
  unfold localRad
  split <;> rfl
lemma localRad_eq_zero {a : ι → E} {v : Place E} (h : ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = 0 := if_pos h
lemma localRad_eq_step {a : ι → E} {v : Place E} (h : ¬ ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = step v := if_neg h
lemma localRad_fin [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    HasFiniteSupport (localRad a) := by
  have h : ∀ᶠ v : Place E in cofinite, ∀ i, v.abv (a i) = 1 :=
    eventually_all.mpr fun i => Place.eventually_one (ha i)
  exact eventually_cofinite.mp <| h.mono fun _ hv =>
    localRad_eq_zero fun i j => (hv i).trans (hv j).symm
end
private lemma abv_eq_iff (v : FinPlace E) (x y : E) :
    (Place.fin v).abv x = (Place.fin v).abv y ↔ v.valuation E x = v.valuation E y := by
  rw [Place.abv_fin, le_antisymm_iff, v.abv_le_iff, v.abv_le_iff, ← le_antisymm_iff]
section
lemma finite_radical_places [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    {v : FinPlace E | ¬ ∀ i j, v.valuation E (a i) = v.valuation E (a j)}.Finite := by
  have hi : Injective (Place.fin : FinPlace E → Place E) := fun _ _ h => Place.fin.inj h
  refine ((localRad_fin ha).preimage hi.injOn).subset ?_
  intro v h
  change localRad a (.fin v) ≠ 0
  rw [localRad_eq_step (fun h' => h fun i j => (abv_eq_iff v _ _).mp (h' i j))]
  exact (step_fin_pos v).ne'
lemma radical_eq_mean (a : ι → E) : radical a = Gauge.mean (localRad a) := by
  let f (v : Place E) := v.weight * localRad a v
  change _ = ∑ᶠ v, f v
  symm
  calc
    ∑ᶠ v, f v = ∑ᶠ v ∈ Set.range Place.fin, f v := by
      rw [finsum_mem_def]
      refine finsum_congr fun v => ?_
      cases v with
      | fin w => rw [Set.indicator_of_mem (Set.mem_range_self _)]
      | inf w => simp [Set.indicator, f, localRad_inf]
    _ = ∑ᶠ w, f (.fin w) := finsum_mem_range (fun _ _ h => Place.fin.inj h)
    _ = radical a := by
      unfold radical
      refine finsum_congr fun w => ?_
      dsimp only [f]
      split
      · rename_i h
        rw [localRad_eq_zero (fun i j => (abv_eq_iff w _ _).mpr (h i j)), mul_zero]
      · rename_i h
        rw [localRad_eq_step (fun hh => h fun i j => (abv_eq_iff w _ _).mp (hh i j))]
        exact weight_mul_step w
lemma radical_nonneg (a : ι → E) : 0 ≤ radical a := by
  rw [radical_eq_mean, Gauge.mean_place]
  exact finsum_nonneg fun v => mul_nonneg v.weight_pos.le (localRad_nonneg a v)
lemma localRad_smul (a : ι → E) {t : E} (ht : t ≠ 0) (v : Place E) :
    localRad (t • a) v = localRad a v := by
  classical
  unfold localRad
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' (v.abv.pos ht).ne']
lemma radical_smul (a : ι → E) {t : E} (ht : t ≠ 0) :
    radical (t • a) = radical a := by
  rw [radical_eq_mean, radical_eq_mean, funext (localRad_smul a ht)]
end
end OAI.NumberTheory.Vojta.Unbounded
end

-- OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
section
section
namespace OAI.NumberTheory.ABC.Curve
open MvPolynomial
variable {σ k : Type*} [Field k]
variable {f : MvPolynomial σ k} {d : ℕ}
lemma eval_smul (hf : f.IsHomogeneous d) (c : k) (P : σ → k) :
    eval (c • P) f = c ^ d * eval P f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hm', Finsupp.degree_apply]
  exact mul_left_comm ..
variable {σ K L : Type*} [CommSemiring K] [Field L] [Algebra K L]
variable {f : MvPolynomial σ K} {d : ℕ}
lemma aeval_smul (hf : f.IsHomogeneous d) (c : L) (P : σ → L) :
    aeval (c • P) f = c ^ d * aeval P f := by
  simpa only [eval_map, aeval_def] using eval_smul (hf.map (algebraMap K L)) c P
end OAI.NumberTheory.ABC.Curve
end


namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ListObstruction → OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound

def H2 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.NoTransport → OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ListObstruction

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun j o p => j (o p)

end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
