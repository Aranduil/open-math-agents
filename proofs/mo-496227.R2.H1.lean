import OMAReductions.R_mo_496227_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Normalized level-one eigenforms in every positive dimension.
-- https://mathoverflow.net/questions/496227/non-vanishing-of-modular-l-functions-on-real-line
-- https://github.com/mjkang-estrella/open-math-agents/blob/299d57dc345adb37948370f295283705dedf6374/research/gln-applications/Newforms.md
-- The coset and Fourier arguments below adapt the indicated portions of
-- constantterm/gln (Apache-2.0, 9924a353b78b2920c20fdf585ae0e302d6206451).
-- The proof uses neither the Petersson inner product nor diagonalizability.

noncomputable section
namespace LevelOneOperators
open OMA.S_mo_496227 Function Filter Topology CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

-- Reindex the Hecke sum, using the projective line over the residue field.
-- GaussianModel/RankTwo/Automorphic/LevelOneMaassForms/HeckeOperator.lean
-- GaussianModel/FiniteCovers/CuspForms/Classical/{Defs,RamanujanRoots}.lean
section
variable {k : Type} [Field k]

def row (x : Option k) : Matrix (Fin 2) (Fin 2) k := x.elim !![0, 0; 0, 1] fun b => !![1, b; 0, 0]

def column (y : Option k) : Matrix (Fin 2) (Fin 2) k := y.elim !![1, 0; 0, 0] fun b => !![0, b; 0, 1]

theorem exists_pairing {M : Matrix (Fin 2) (Fin 2) k} (h : M.det ≠ 0) : ∃ e : Option k → Option k, Injective e ∧ ∀ y, row (e y) * M * column y = 0 := by
  let r (x : Option k) (s t : k) := x.elim t (s + · * t)
  let c (y : Option k) (i) := y.elim (M i 0) (M i 0 * · + M i 1)
  have (s t : k) : ∃ x, r x s t = 0 := by
    by_cases z : t = 0
    exacts [⟨none, z⟩, ⟨some (-s / t), by simp [r, z]⟩]
  choose e z using fun y => this (c y 0) (c y 1)
  rw [Matrix.det_fin_two] at h
  refine ⟨e, fun y y' q => ?_, fun y => ?_⟩ <;> have a := z y
  · have b := z y'
    rw [q] at a; clear q z
    generalize e y' = x at a b
    cases x <;> cases y <;> cases y' <;> simp only [r, c, Option.elim] at a b <;> grind
  · clear z; generalize e y = x at a
    rw [M.eta_fin_two]
    cases x <;> cases y <;> simp [r, c, row, column, ← Matrix.ext_iff] at a ⊢ <;> linear_combination a

end
def coset {p : ℕ} (x : Option (ZMod p)) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![p, 0; 0, 1] fun b => !![1, b.val; 0, p]

@[simp] theorem det_coset {p : ℕ} (x : Option (ZMod p)) : (coset x).det = p := by cases x <;> simp [coset]

variable {M : ℕ}
abbrev reduce (M : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod M) := (Int.castRingHom _).mapMatrix

theorem det_reduce (γ : SL(2, ℤ)) : (reduce M γ).det = 1 := by rw [← RingHom.map_det, γ.2, map_one]

theorem exists_perm (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    ∃ e : Option (ZMod p) → Option (ZMod p), Bijective e ∧ ∀ y, ∃ s : SL(2, ℤ), coset (e y) * γ = s * coset y := by
  obtain ⟨e, i, z⟩ := exists_pairing (M := reduce p γ) (by rw [det_reduce]; simp)
  refine ⟨e ∘ Option.map Neg.neg, (i.comp (Option.map_injective neg_injective)).bijective_of_finite, fun y => ?_⟩
  have a (x : Option (ZMod p)) : row x = reduce p (coset x) := by cases x <;> simp [← Matrix.ext_iff, row, coset]
  have b : column (y.map Neg.neg) = reduce p (coset y).adjugate := by cases y <;> simp [← Matrix.ext_iff, column, coset]
  replace z := z (y.map Neg.neg)
  rw [a, b, ← map_mul, ← map_mul] at z
  choose s q using fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (Matrix.ext_iff.2 z i j)
  have n : (p : ℤ) ≠ 0 := NeZero.ne _
  have r : coset (e (y.map Neg.neg)) * γ.1 = .of s * coset y := smul_right_injective _ n (by
    have : coset (e (y.map Neg.neg)) * γ.1 * (coset y).adjugate = (p : ℤ) • Matrix.of s := Matrix.ext q
    beta_reduce; rw [← smul_mul_assoc _ (Matrix.of s), ← this, mul_assoc _ _ (coset y), Matrix.adjugate_mul, det_coset, mul_smul_one])
  exact ⟨⟨.of s, mul_right_cancel₀ n (by simpa using congrArg Matrix.det r.symm)⟩, r⟩

variable {k : ℕ} (p : ℕ) [Fact p.Prime]
abbrev liftMat : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℝ := (Int.castRingHom ℝ).mapMatrix

def rep (x : Option (ZMod p)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (liftMat (coset x)) (by
    rw [← RingHom.map_det, det_coset]; simp [NeZero.ne p])

theorem rep_det (x : Option (ZMod p)) : (rep p x).det.val = p := by
  change (liftMat (coset x)).det = _
  rw [← RingHom.map_det, det_coset]
  simp

theorem rep_pos (x : Option (ZMod p)) : 0 < (rep p x).det.val := by
  rw [rep_det]; exact_mod_cast (Fact.out : p.Prime).pos

theorem rep_upper (x : Option (ZMod p)) : rep p x 1 0 = 0 := by
  change liftMat (coset x) 1 0 = 0
  cases x <;> simp [coset,liftMat]

theorem rep_mul {x y : Option (ZMod p)} {γ s : SL(2, ℤ)}
    (h : coset x * γ = s * coset y) :
    rep p x * γ.mapGL ℝ = s.mapGL ℝ * rep p y := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  change liftMat (coset x) * liftMat γ.1 = liftMat s.1 * liftMat (coset y)
  rw [← map_mul, h, map_mul]

variable (f : LevelOneCuspForm k)

def sumOp : ℍ → ℂ := ∑ x : Option (ZMod p), (f : ℍ → ℂ) ∣[(k:ℤ)] (rep p x)

theorem sum_invariant (γ : SL(2, ℤ)) : sumOp p f ∣[(k:ℤ)] (γ.mapGL ℝ) = sumOp p f := by
  obtain ⟨e,he,r⟩ := exists_perm p γ
  unfold sumOp
  rw [SlashAction.sum_slash, ← Equiv.sum_comp (Equiv.ofBijective e he)]
  apply Finset.sum_congr rfl
  intro y _
  obtain ⟨s,hs⟩ := r y
  rw [Equiv.ofBijective_apply, ← SlashAction.slash_mul, rep_mul p hs, SlashAction.slash_mul,
    SlashInvariantForm.slash_action_eqn f _ (show s.mapGL ℝ ∈ 𝒮ℒ from ⟨s,rfl⟩)]

theorem sum_decay : IsZeroAtImInfty (sumOp p f) := by
  have h : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 0) := CuspFormClass.zero_at_infty f
  have hx (x : Option (ZMod p)) : Tendsto ((f : ℍ → ℂ) ∣[(k:ℤ)] (rep p x)) atImInfty (𝓝 0) := by
    have t := h.comp (tendsto_smul_atImInfty (rep_upper p x))
    simp only [slash_def, denom, rep_upper, Complex.ofReal_zero, zero_mul, zero_add,
      σ, if_pos (rep_pos p x), ContinuousAlgEquiv.refl_apply]
    simpa only [zero_mul, Function.comp_apply] using (t.mul_const (((|(rep p x).det.val|:ℝ):ℂ) ^ ((k:ℤ)-1))).mul_const
      (((rep p x 1 1:ℝ):ℂ) ^ (-(k:ℤ)))
  simpa only [sumOp, IsZeroAtImInfty, ZeroAtFilter, Finset.sum_const_zero, ← Finset.sum_apply] using
    tendsto_finsetSum Finset.univ (fun x _ => hx x)

def applyOp : LevelOneCuspForm k where
  toFun := sumOp p f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact sum_invariant p f γ
  holo' := MDifferentiable.sum (fun x _ => (ModularFormClass.holo f).slash _ (rep p x))
  zero_at_cusps' := by
    intro c hc
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
    intro γ _
    change IsZeroAtImInfty (sumOp p f ∣[(k:ℤ)] (γ.mapGL ℝ))
    rw [sum_invariant]
    exact sum_decay p f

def T (k : ℕ) : Module.End ℂ (LevelOneCuspForm k) where
  toFun := applyOp p
  map_add' f g := by
    ext z
    change sumOp p (f+g) z = sumOp p f z + sumOp p g z
    simp [sumOp, Finset.sum_add_distrib]
  map_smul' c f := by
    ext z
    change sumOp p (c • f) z = c • sumOp p f z
    have hs (x : Option (ZMod p)) : σ (rep p x) c = c := by rw [σ, if_pos (rep_pos p x)]; rfl
    simp [sumOp, ModularForm.smul_slash, hs, Finset.mul_sum, mul_add]


end LevelOneOperators
end
noncomputable section
namespace LevelOneOperators
open OMA.S_mo_496227 Function Filter Topology CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

variable {k : ℕ} (p : ℕ) [Fact p.Prime] (f : LevelOneCuspForm k)

lemma rep_val (x : Option (ZMod p)) (i j : Fin 2) :
    rep p x i j = (coset x i j : ℝ) := rfl

lemma formula (hk : 0 < (k:ℤ)) (z : ℍ) :
    T p k f z = (p:ℂ)^(k-1) * f (ofComplex (p*z)) +
      (∑ b ∈ Finset.range p, f (ofComplex ((z+b)/p))) / p := by
  have hk' : (k:ℤ)-1 = ((k-1:ℕ):ℤ) := by omega
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have slash (x : Option (ZMod p)) :
      ((f : ℍ → ℂ) ∣[(k:ℤ)] (rep p x)) z =
        f (ofComplex (num (rep p x) z / denom (rep p x) z)) * (p:ℂ)^((k:ℤ)-1)
          * denom (rep p x) z ^ (-(k:ℤ)) := by
    rw [slash_apply, ← coe_smul_of_det_pos (rep_pos p x), ofComplex_apply, σ,
        if_pos (rep_pos p x), abs_of_pos (rep_pos p x), rep_det, Complex.ofReal_natCast]
    rfl
  change sumOp p f z = _
  rw [sumOp, Finset.sum_apply, Fintype.sum_option, ← Finset.sum_nbij'
    (s := .univ) (ZMod.val (n := p)) Nat.cast (by simp [ZMod.val_lt]) (by simp)
    (by simp) (fun _ m => ZMod.val_cast_of_lt (Finset.mem_range.1 m)) fun _ _ => rfl]
  congr 1
  · rw [slash]
    simp [denom, num, rep_val, coset, hk', mul_comm]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [slash]
    simp only [num, denom, rep_val, coset, Option.elim]
    have h : (p:ℂ)^((k:ℤ)-1) * (p:ℂ)^(-(k:ℤ)) = (p:ℂ)⁻¹ := by
      rw [← zpow_add₀ hn, show (k:ℤ)-1 + -(k:ℤ) = -1 by ring, zpow_neg_one]
    simp [mul_assoc, div_eq_mul_inv, -ZMod.natCast_val]
    exact Or.inl (by simpa using h)

-- Adapt the q-series rearrangements in AutomorphicForms/GeneralLinear/
-- NumberFields/AutomorphicForms/Examples/RamanujanTau.lean, lines 38-77.
open Complex
def e (w : ℂ) : ℂ := cexp (2 * π * I * w)

theorem hasSum (w : ℂ) (hw : 0 < w.im) : HasSum (fun m => fourierCoefficient f m * e w ^ m) (f (ofComplex w)) := by
  have := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL (ofComplex w)
  simpa [Function.Periodic.qParam, ofComplex_apply_of_im_pos hw, fourierCoefficient, e] using this

variable {p : ℕ}

theorem hasSum_up (hp : 0 < p) (z : ℍ) :
    HasSum (fun n => (if p ∣ n then fourierCoefficient f (n / p) else 0) * e z ^ n) (f (ofComplex (p * z))) := by
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff]
  · apply (hasSum f (p * z) (by simpa [hp] using z.im_pos)).congr_fun
    intro m
    have : e (p * z) = e z ^ p := by rw [e, e, ← exp_nat_mul]; congr 1; ring
    simp [Function.comp, this, pow_mul, Nat.mul_div_cancel_left _ hp]
  · intro n hn
    rw [if_neg, zero_mul]
    rintro ⟨c, rfl⟩; exact hn ⟨c, rfl⟩

theorem hasSum_down (hp : 0 < p) (z : ℍ) :
    HasSum (fun n => fourierCoefficient f (p * n) * e z ^ n) ((∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ζ := isPrimitiveRoot_exp p hp.ne'
  have he (b : ℕ) : e ((z + b) / p) = e (z / p) * cexp (2 * π * I / p) ^ b := by
    rw [e, e, ← exp_nat_mul, ← exp_add]; congr 1; ring
  have h := (hasSum_sum (s := .range p) fun b _ => hasSum f ((z + b) / p)
    (by rw [div_natCast_im]; exact div_pos (by simpa using z.im_pos) (by exact_mod_cast hp))).div_const (p : ℂ)
  have h' (m : ℕ) : ∑ b ∈ .range p, fourierCoefficient f m * e ((z + b) / p) ^ m = fourierCoefficient f m * e (z / p) ^ m * ∑ b ∈ .range p, (cexp (2 * π * I / p) ^ m) ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [he, mul_pow, ← pow_mul, ← pow_mul, mul_comm b m, mul_assoc (fourierCoefficient f m)]
  simp only [h'] at h
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff] at h
  · apply h.congr_fun
    intro m
    have : e z = e (z / p) ^ p := by rw [e, e, ← exp_nat_mul]; congr 1; field_simp
    simp only [Function.comp, this, pow_mul, ζ.pow_eq_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · intro n hn
    have h1 : cexp (2 * π * I / p) ^ n ≠ 1 := fun h => by
      obtain ⟨c, rfl⟩ := (ζ.pow_eq_one_iff_dvd n).1 h; exact hn ⟨c, rfl⟩
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, ζ.pow_eq_one]; simp

theorem coeff (hk : 0 < (k:ℤ)) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    fourierCoefficient (T p k f) n = fourierCoefficient f (p*n) +
      if p ∣ n then (p:ℂ)^(k-1)*fourierCoefficient f (n/p) else 0 := by
  have hp := (Fact.out : p.Prime).pos
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun m => fourierCoefficient f (p*m) +
    if p ∣ m then (p:ℂ)^(k-1)*fourierCoefficient f (m/p) else 0)
    one_pos one_mem_strictPeriods_SL (f := T p k f)
  intro z
  rw [formula p f hk]
  apply (((hasSum_up f hp z).mul_left ((p:ℂ)^(k-1))).add (hasSum_down f hp z)).congr_fun
  intro m
  simp only [smul_eq_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one, e]
  split_ifs <;> ring

theorem ext_coeff (g : LevelOneCuspForm k) (h : ∀ n, fourierCoefficient f n = fourierCoefficient g n) : f = g := by
  ext z
  have e1 := hasSum f z z.im_pos
  have e2 := hasSum g z z.im_pos
  rw [ofComplex_apply] at e1 e2
  exact e1.unique (e2.congr_fun (fun n => by rw [h]))

theorem coeff_smul (c : ℂ) (n : ℕ) : fourierCoefficient (c • f) n = c * fourierCoefficient f n := by
  unfold fourierCoefficient
  rw [show ((c • f : LevelOneCuspForm k) : ℍ → ℂ) = c • (f : ℍ → ℂ) from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp

end LevelOneOperators
end

noncomputable section
namespace LevelOneOperators
open OMA.S_mo_496227
open scoped MatrixGroups
variable {k : ℕ} (f : LevelOneCuspForm k)

theorem composed (hk : 0 < (k:ℤ)) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (n : ℕ) :
    fourierCoefficient (T p k (T q k f)) n =
      fourierCoefficient f (p*q*n) +
      (if q ∣ n then (q:ℂ)^(k-1)*fourierCoefficient f (p*(n/q)) else 0) +
      (if p ∣ n then (p:ℂ)^(k-1)*fourierCoefficient f (q*(n/p)) else 0) +
      if p*q ∣ n then (p:ℂ)^(k-1)*(q:ℂ)^(k-1)*fourierCoefficient f (n/(p*q)) else 0 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have co : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have h : (if q ∣ p*n then (q:ℂ)^(k-1)*fourierCoefficient f (p*n/q) else 0) =
      if q ∣ n then (q:ℂ)^(k-1)*fourierCoefficient f (p*(n/q)) else 0 := by
    by_cases h : q ∣ n
    · simp [h, dvd_mul_of_dvd_right h p, Nat.mul_div_assoc p h]
    · simp [h, hq.dvd_mul, co]
  rw [coeff _ hk, coeff _ hk, coeff _ hk, h, ← Nat.mul_assoc, Nat.mul_comm q p]
  by_cases hn : p ∣ n
  · have hd : q ∣ n/p ↔ p*q ∣ n := by rw [Nat.dvd_div_iff_mul_dvd hn, Nat.mul_comm]
    simp only [if_pos hn, hd, Nat.div_div_eq_div_mul]
    split_ifs <;> ring
  · have hd : ¬ p*q ∣ n := fun h => hn (dvd_trans (dvd_mul_right p q) h)
    simp [hn,hd]

def primeOp (p : Nat.Primes) (k : ℕ) : Module.End ℂ (LevelOneCuspForm k) :=
  @T p.val ⟨p.2⟩ k

theorem commute (hk : 0 < (k:ℤ)) (p q : Nat.Primes) :
    primeOp p k (primeOp q k f) = primeOp q k (primeOp p k f) := by
  have : Fact p.val.Prime := ⟨p.2⟩
  have : Fact q.val.Prime := ⟨q.2⟩
  unfold primeOp
  by_cases he : p = q
  · rw [he]
  apply ext_coeff
  intro n
  have h : p.val ≠ q.val := fun h => he (Subtype.ext h)
  rw [composed f hk h, composed f hk h.symm, Nat.mul_comm q.val p.val,
      mul_comm ((q.val:ℂ) ^ (k-1)) ((p.val:ℂ) ^ (k-1))]
  ring

end LevelOneOperators
end
namespace LevelOneOperators
open OMA.S_mo_496227
noncomputable section

def conv (w : ℕ) (a : ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ d ∈ (m.gcd n).divisors, (d:ℂ)^w * a (m*n/d^2)

theorem conv_comm (w : ℕ) (a : ℕ → ℂ) (m n : ℕ) : conv w a m n = conv w a n m := by
  simp only [conv, Nat.gcd_comm m n, Nat.mul_comm m n]

theorem conv_split (w : ℕ) (a : ℕ → ℂ) {p m n : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hn : 0 < n) :
    conv w a (p*m) n =
    (∑ d ∈ (m.gcd n).divisors.filter (fun d => ¬ p ∣ d), (d:ℂ)^w * a (p*(m*n)/d^2)) +
    if p ∣ n then (p:ℂ)^w * conv w a m (n/p) else 0 := by
  have prod := Nat.mul_pos hp.pos hm
  have mem (b c d : ℕ) (hb : 0 < b) :
      d ∈ (b.gcd c).divisors ↔ d ∣ b ∧ d ∣ c := by
    rw [Nat.mem_divisors, Nat.dvd_gcd_iff, and_iff_left (Nat.gcd_pos_of_pos_left _ hb).ne']
  unfold conv
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => p ∣ d), add_comm]
  congr 1
  · apply Finset.sum_congr
    · ext d
      rw [Finset.mem_filter, Finset.mem_filter, mem _ _ _ prod, mem _ _ _ hm]
      constructor
      · rintro ⟨⟨hd,hn'⟩,h⟩
        have co := (hp.coprime_iff_not_dvd.mpr h).symm
        exact ⟨⟨co.dvd_of_dvd_mul_left hd,hn'⟩,h⟩
      · exact fun ⟨⟨hd,hn'⟩,h⟩ => ⟨⟨dvd_mul_of_dvd_right hd _,hn'⟩,h⟩
    · intro d _
      rw [Nat.mul_assoc]
  · split_ifs with h
    · obtain ⟨r,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hp.pos, Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (fun d => p*d) (fun d => d/p) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        rw [mem _ _ _ hm] at hd
        exact Finset.mem_filter.mpr ⟨(mem _ _ _ prod).mpr
          ⟨Nat.mul_dvd_mul_left _ hd.1,Nat.mul_dvd_mul_left _ hd.2⟩, dvd_mul_right _ _⟩
      · intro d hd
        obtain ⟨hd,hpd⟩ := Finset.mem_filter.mp hd
        obtain ⟨t,rfl⟩ := hpd
        rw [Nat.mul_div_cancel_left _ hp.pos, mem _ _ _ hm]
        rw [mem _ _ _ prod, Nat.mul_dvd_mul_iff_left hp.pos, Nat.mul_dvd_mul_iff_left hp.pos] at hd
        exact hd
      · exact fun _ _ => Nat.mul_div_cancel_left _ hp.pos
      · exact fun _ hd => Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro d _
        have hx : p*m*(p*r) = p^2*(m*r) := by ring
        rw [hx, mul_pow, Nat.mul_div_mul_left _ _ (pow_pos hp.pos _), Nat.cast_mul, mul_pow, mul_assoc]
    · apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨hd,hpd⟩ := Finset.mem_filter.mp hd
      exact (h (hpd.trans ((mem _ _ _ prod).mp hd).2)).elim

theorem full_relation {a : ℕ → ℂ} {w : ℕ} (one : a 1 = 1)
    (hp : ∀ p : ℕ, p.Prime → ∀ n, a p * a n = a (p*n) +
      if p ∣ n then (p:ℂ)^w * a (n/p) else 0) :
    ∀ m n : ℕ, 0 < m → 0 < n → a m * a n = conv w a m n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hm hn
    by_cases h1 : m = 1
    · simp [h1,conv,one]
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨t,rfl⟩ := hd
    have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at hm
    have hlt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp'.one_lt ht
    have L : conv w a (p*t) n + (if p ∣ t then (p:ℂ)^w * conv w a (t/p) n else 0) =
        conv w a t (p*n) + (if p ∣ n then (p:ℂ)^w * conv w a t (n/p) else 0) := by
      rw [conv_comm w a t (p*n), conv_split w a hp' ht hn, conv_split w a hp' hn ht,
         Nat.gcd_comm n t, Nat.mul_comm n t, conv_comm w a n (t/p)]
      ring
    rw [eq_sub_iff_add_eq.mpr (hp p hp' t).symm,
      sub_mul, mul_comm (a p), mul_assoc, hp p hp' n, mul_add,
      ih _ hlt _ ht (Nat.mul_pos hp'.pos hn)]
    have ht' : (if p ∣ t then (p:ℂ)^w * a (t/p) else 0) * a n =
        if p ∣ t then (p:ℂ)^w * conv w a (t/p) n else 0 := by
      split_ifs with h
      · exact (mul_assoc ..).trans (congrArg _ (ih _ (lt_of_le_of_lt (Nat.div_le_self t p) hlt)
          n (Nat.div_pos (Nat.le_of_dvd ht h) hp'.pos) hn))
      · simp
    have hn' : a t * (if p ∣ n then (p:ℂ)^w * a (n/p) else 0) =
        if p ∣ n then (p:ℂ)^w * conv w a t (n/p) else 0 := by
      split_ifs with h
      · rw [mul_left_comm, ih _ hlt _ ht (Nat.div_pos (Nat.le_of_dvd hn h) hp'.pos)]
      · simp
    rw [ht', hn', ← L, add_sub_cancel_right]
end
end LevelOneOperators
namespace LevelOneOperators
/- A minimal nonzero joint invariant subspace suffices. Each endomorphism
has an eigenvalue on it, and the corresponding eigenspace is again stable. -/
theorem joint {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (A : ι → Module.End ℂ V)
    (comm : ∀ i j x, A i (A j x) = A j (A i x)) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, A i x = c • x := by
  classical
  let S : Set (Submodule ℂ V) :=
    {U | U ≠ ⊥ ∧ ∀ i (x : V), x ∈ U → A i x ∈ U}
  have nt : S.Nonempty := ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨U,hu,hmin⟩ := wellFounded_lt.has_min S nt
  obtain ⟨hne,hU⟩ := hu
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨x,hx0,fun i => ?_⟩
  let B : Module.End ℂ U := (A i).restrict (hU i)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue B
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  have ey : A i y = c • (y:V) :=
    congrArg (fun a : U => (a:V)) (Module.End.mem_eigenspace_iff.mp hy.1)
  let W := U ⊓ (A i).eigenspace c
  have hw : W ∈ S := by
    constructor
    · intro hbot
      have m : (y:V) ∈ W := ⟨y.2,Module.End.mem_eigenspace_iff.mpr ey⟩
      rw [hbot] at m
      exact hy.2 (Subtype.ext (by simpa using m))
    · intro j z hz
      refine ⟨hU j z hz.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [comm,Module.End.mem_eigenspace_iff.mp hz.2,map_smul]
  have hle : W ≤ U := inf_le_left
  have e : U = W := (hle.eq_or_lt.resolve_right (hmin W hw)).symm
  have m : x ∈ W := e ▸ hx
  exact ⟨c, Module.End.mem_eigenspace_iff.mp m.2⟩
end LevelOneOperators

namespace LevelOneOperators
open OMA.S_mo_496227 CongruenceSubgroup ModularForm
open scoped MatrixGroups
variable {k : ℕ} {f : LevelOneCuspForm k}

theorem recur (hk : 0 < (k:ℤ))
    (h : ∀ p : Nat.Primes, ∃ c : ℂ, primeOp p k f = c • f)
    {p : ℕ} (hp : p.Prime) :
    ∃ c : ℂ, ∀ n, c * fourierCoefficient f n = fourierCoefficient f (p*n) +
      if p ∣ n then (p:ℂ)^(k-1)*fourierCoefficient f (n/p) else 0 := by
  obtain ⟨c,hc⟩ := h ⟨p,hp⟩
  have : Fact p.Prime := ⟨hp⟩
  change T p k f = c • f at hc
  exact ⟨c,fun n => by rw [← coeff_smul f c n, ← hc, coeff f hk]⟩

theorem first_ne (hk : 0 < (k:ℤ)) (hf : f ≠ 0)
    (h : ∀ p : Nat.Primes, ∃ c : ℂ, primeOp p k f = c • f) :
    fourierCoefficient f 1 ≠ 0 := by
  intro hz
  apply hf
  have h0 : fourierCoefficient f 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  have van (n : ℕ) : fourierCoefficient f n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · exact h0
      by_cases h1 : n = 1
      · exact h1 ▸ hz
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn
      have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
      obtain ⟨c,hc⟩ := recur hk h hp
      simpa [ih m lt, ih (m/p) (lt_of_le_of_lt (Nat.div_le_self m p) lt),eq_comm] using hc m
  apply ext_coeff
  intro n
  rw [van, show (0 : LevelOneCuspForm k) = (0:ℂ) • f by simp, coeff_smul, zero_mul]

theorem normalized (hk : 0 < (k:ℤ)) (hf : fourierCoefficient f 1 = 1)
    (h : ∀ p : Nat.Primes, ∃ c : ℂ, primeOp p k f = c • f) :
    IsNormalizedHeckeEigenform f := by
  refine ⟨hf,full_relation (w := k-1) hf ?_⟩
  intro p hp
  obtain ⟨c,hc⟩ := recur hk h hp
  have he : c = fourierCoefficient f p := by simpa [hf,hp.not_dvd_one] using hc 1
  exact he ▸ hc

theorem exists_normalized : OMA.R_mo_496227_R2.H1 := by
  intro k hk dim
  have : FiniteDimensional ℂ (LevelOneCuspForm k) := Module.finite_of_finrank_pos dim
  have : Nontrivial (LevelOneCuspForm k) := (Module.finrank_pos_iff_of_free ℂ _).mp dim
  obtain ⟨f,hf,h⟩ := joint (fun p => primeOp p k) (fun p q g => commute g hk p q)
  have hn := first_ne hk hf h
  let z := (fourierCoefficient f 1)⁻¹
  refine ⟨z • f,normalized hk ?_ ?_⟩
  · rw [coeff_smul, inv_mul_cancel₀ hn]
  · intro p
    obtain ⟨c,hc⟩ := h p
    exact ⟨c,by rw [map_smul,hc,smul_comm]⟩

end LevelOneOperators
theorem OMA.solution : OMA.R_mo_496227_R2.H1 :=
  LevelOneOperators.exists_normalized
